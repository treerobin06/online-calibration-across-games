#!/usr/bin/env python3
"""Binary exponent intervals and constructive bounds on a shared exponent axis."""
from __future__ import annotations

import csv
import os
import re
from fractions import Fraction
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent

import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from matplotlib.lines import Line2D
from matplotlib.patches import Polygon, Rectangle
import matplotlib as mpl
from matplotlib import font_manager
import paper_plot_style as pps


def read_bounds():
    """Read cumulative intervals and check provenance against the manuscript."""
    with (SCRIPT_DIR / "data/fig2_exponent_bracket.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    assert [r["key"] for r in rows] == [
        "foster", "qv", "dagan", "zhang", "dai", "chen", "zou", "ours"
    ]
    tex = (SCRIPT_DIR / "main.tex").read_text(encoding="utf-8")
    bib = (SCRIPT_DIR / "refs.bib").read_text(encoding="utf-8")
    sources = set(re.findall(r"@\w+\{(\w+),", bib))
    sources.update(re.findall(r"\\label\{(thm:[^}]+)\}", tex))
    bounds = {}
    for item in rows:
        lo, hi = Fraction(item["lo"]), Fraction(item["hi"])
        assert 0 < lo < hi <= Fraction(2, 3)
        for side in ("lo_source", "hi_source"):
            assert item[side].split()[0] in sources, item[side]
        assert item["open_lower"] in ("yes", "no")
        assert item["qualitative_upper"] in ("yes", "no")
        if item["qualitative_upper"] == "yes":
            assert hi == Fraction(2, 3)
        bounds[item["key"]] = (lo, hi)
    for (a, b), (c, d) in zip(list(bounds.values()), list(bounds.values())[1:]):
        assert a <= c and d <= b
    macro_source = (SCRIPT_DIR / "macros_v2.tex").read_text(encoding="utf-8")
    macros = {k: Fraction(r) for k, r in re.findall(
        r"\\newcommand\{\\(GF\w+)\}\{(\d+/\d+)\}", macro_source)}
    assert r"\input{macros_v2}" in tex
    assert r"\label{tab:certificates}" in tex
    for side, g in zip(("Lo", "Hi"), bounds["ours"]):
        s = macros["GFs" + side + "Frac"]
        assert (1 + s) / (2 + s) == macros["GFg" + side + "Frac"] == g
    assert bounds["ours"] == (Fraction(45161895, 78716327), Fraction(605391, 1000000))
    assert macros["GFPolyBinFrac"] == bounds["ours"][1]
    assert macros["GFZouPolyFrac"] == Fraction(500, 779)
    assert macros["GFDimSepCleanExp"] == Fraction(5, 8)
    assert macros["GFDimSepFullExp"] == Fraction(112349125321, 175633644525)
    assert bounds["chen"] == (Fraction(1387, 2500), Fraction(40, 61))
    assert bounds["zou"] == (Fraction(5711468219, 10**10), Fraction(3000, 4703))
    return rows, bounds, macros


def build_fig2(out_dir: str = "figures", theme: str = "neutral") -> str:
    pal = pps.get_palette(theme)
    source_rows, bounds, macros = read_bounds()
    g_lo, g_hi = bounds["ours"]
    zou_lo, zou_hi = bounds["zou"]
    assert zou_lo < Fraction(4, 7) < g_lo < g_hi < Fraction(8, 13) < zou_hi
    widths = {key: hi - lo for key, (lo, hi) in bounds.items()}
    red_chen = float((1 - widths["ours"] / widths["chen"]) * 100)
    red_zou = float((1 - widths["ours"] / widths["zou"]) * 100)
    assert abs(red_chen - 68.63) < 0.05
    assert abs(red_zou - 52.56) < 0.05

    rows = []
    for item in source_rows:
        key = item["key"]
        if key == "ours":
            kind = "hero"
        elif key == "zou":
            kind = "rival"
        elif key in {"dai", "chen"}:
            kind = "recent"
        elif key in {"dagan", "zhang"}:
            kind = "mid"
        else:
            kind = "old"
        lo, hi = bounds[key]
        rows.append((
            key,
            item["label"],
            float(lo),
            float(hi),
            item["open_lower"] == "yes",
            item["qualitative_upper"] == "yes",
            kind,
            float(hi - lo),
        ))

    fig, (ax_top, ax_bot) = pps.fig_single(
        height=3.48,
        nrows=2,
        ncols=1,
        venue="icml",
        theme=theme,
        sans=True,
        gridspec_kw={"height_ratios": [1.86, 1.18]},
    )
    fig.set_constrained_layout_pads(w_pad=0.02, h_pad=0.03, hspace=0.07)

    mpl.rcParams.update({
        "text.usetex": True,
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "Nimbus Sans", "Arial"],
        "text.latex.preamble": r"\renewcommand{\familydefault}{\sfdefault}",
        "pdf.compression": 9,
    })
    n = len(rows)
    ys = list(range(n - 1, -1, -1))
    ref_4_7 = 4.0 / 7.0
    ref_8_13 = 8.0 / 13.0
    x_min_top, x_max_top = 0.492, 0.674

    # ==================== PANEL (a): 28-YEAR CONVERGING CORRIDOR ====================
    ax_top.spines["left"].set_visible(False)
    ax_top.set_axisbelow(True)
    ax_top.grid(False)

    # Spotlight row bands + crisp left accent stripes (Zou rose, Ours blue)
    ax_top.axhspan(0.54, 1.46, color="#FBF1F2", zorder=0, lw=0)
    ax_top.axhspan(-0.46, 0.46, color=pal["tint"], zorder=0, lw=0)
    ax_top.add_patch(
        Rectangle((x_min_top, 0.54), 0.0026, 0.92, facecolor=pal["rival"], edgecolor="none", zorder=1)
    )
    ax_top.add_patch(
        Rectangle((x_min_top, -0.46), 0.0032, 0.92, facecolor=pal["hero"], edgecolor="none", zorder=1)
    )

    # Shaded converging funnel along cumulative running-best envelope (zero outward zig-zag!)
    env_lo, env_hi = [], []
    cur_lo, cur_hi = 0.0, 1.0
    for r in rows:
        cur_lo = max(cur_lo, r[2])
        cur_hi = min(cur_hi, r[3])
        env_lo.append(cur_lo)
        env_hi.append(cur_hi)

    for idx in range(n - 1):
        y0, y1 = ys[idx], ys[idx + 1]
        kind1 = rows[idx + 1][6]
        if kind1 == "hero":
            fcol, falpha = pal["hero"], 0.24
        elif kind1 == "aux":
            fcol, falpha = pal["aux2"], 0.18
        elif kind1 == "rival":
            fcol, falpha = pal["rival"], 0.18
        else:
            fcol, falpha = pal["pebble"], 0.14
        poly = Polygon(
            [(env_lo[idx], y0), (env_hi[idx], y0), (env_hi[idx + 1], y1), (env_lo[idx + 1], y1)],
            closed=True,
            facecolor=fcol,
            edgecolor="none",
            alpha=falpha,
            zorder=1,
        )
        ax_top.add_patch(poly)

    # Crisp dotted cumulative running-best funnel envelope edges
    ax_top.plot(
        env_lo, ys, color=pal["pebble"], ls=":", lw=0.85, alpha=0.88, zorder=1.6
    )
    ax_top.plot(
        env_hi, ys, color=pal["pebble"], ls=":", lw=0.85, alpha=0.88, zorder=1.6
    )

    # Subtle between-row dividers (placed strictly BETWEEN rows at y = i + 0.5)
    for y_sep in (6.5, 5.5, 4.5, 3.5, 2.5, 1.5):
        ax_top.axhline(y_sep, color=pal["grid"], lw=0.45, alpha=0.80, zorder=0.5)

    # Vertical reference landmarks (1/2, 2/3 faint dotted; 4/7, 8/13 crisp dashed blue)
    for xv in (0.5, 2.0 / 3.0):
        ax_top.axvline(xv, color=pal["pebble"], ls=":", lw=0.65, alpha=0.58, zorder=1.2)
    for xv in (ref_4_7, ref_8_13):
        ax_top.axvline(xv, color=pal["hero"], ls="--", lw=0.85, alpha=0.62, zorder=1.4)

    # Progressive stroke weights & grayscale -> slate -> rose -> indigo -> hero blue
    for y, (key, label, lo, hi, lo_open, hi_unspec, kind, wval) in zip(ys, rows):
        if kind == "hero":
            col, edge, lw, ms, z = pal["hero"], pal["hero_deep"], 3.5, 4.9, 5
        elif kind == "aux":
            col, edge, lw, ms, z = pal["aux2"], "#484B84", 2.7, 4.4, 4.5
        elif kind == "rival":
            col, edge, lw, ms, z = pal["rival"], pal["rival_deep"], 2.5, 4.3, 4
        elif kind == "recent":
            col, edge, lw, ms, z = pal["dark"], pal["dark"], 2.0, 3.9, 3
        elif kind == "mid":
            col, edge, lw, ms, z = "#555E68", "#555E68", 1.8, 3.7, 2.5
        else:
            col, edge, lw, ms, z = pal["ctx"], pal["pebble"], 1.5, 3.5, 2

        if hi_unspec:
            hi_draw = hi - 0.0045
            ax_top.plot([lo, hi_draw], [y, y], color=col, lw=lw, ls="--", zorder=z, solid_capstyle="butt")
            ax_top.plot(
                [hi - 0.002], [y], marker="<", markersize=ms + 0.7,
                color=col, markerfacecolor=col, markeredgecolor=col, zorder=z + 1,
                linestyle="none", linewidth=0.0,
            )
        else:
            ax_top.plot([lo, hi], [y, y], color=col, lw=lw, zorder=z, solid_capstyle="butt")
            if kind == "hero":
                ax_top.plot(
                    [hi], [y], marker="s", markersize=ms + 0.3,
                    color=edge, markerfacecolor=edge, markeredgecolor="white",
                    markeredgewidth=0.65, zorder=z + 2, linestyle="none", linewidth=0.0,
                )
            else:
                ax_top.plot(
                    [hi], [y], marker="s", markersize=ms,
                    color=edge, markerfacecolor=col, markeredgecolor=edge,
                    markeredgewidth=0.8, zorder=z + 1, linestyle="none", linewidth=0.0,
                )

        mfc = "#EEF4FC" if (lo_open and kind == "hero") else ("#F1F1FA" if (lo_open and kind == "aux") else ("#FBF1F2" if (lo_open and kind == "rival") else ("white" if lo_open else col)))
        ax_top.plot(
            [lo], [y], marker="o", markersize=ms + 0.3,
            color=edge, markerfacecolor=mfc, markeredgecolor=edge,
            markeredgewidth=1.15 if lo_open else 0.85, zorder=z + 2, linestyle="none", linewidth=0.0,
        )

    # Top milestone ticks via twiny (grid explicitly disabled!)
    ax_top_x2 = ax_top.twiny()
    ax_top_x2.grid(False)
    ax_top_x2.set_xlim(x_min_top, x_max_top)
    ax_top_x2.set_xticks([0.5, ref_4_7, ref_8_13, 2.0 / 3.0])
    ax_top_x2.set_xticklabels(["1/2", "4/7", "8/13", "2/3"], fontsize=7.1)
    for sp in ax_top_x2.spines.values():
        sp.set_visible(False)
    ax_top_x2.tick_params(axis="x", length=0, pad=1.5)
    top_x_lbls = ax_top_x2.get_xticklabels()
    top_x_lbls[0].set_color(pal["pebble"])
    top_x_lbls[1].set_color(pal["hero_deep"])
    top_x_lbls[1].set_fontweight("bold")
    top_x_lbls[2].set_color(pal["hero_deep"])
    top_x_lbls[2].set_fontweight("bold")
    top_x_lbls[3].set_color(pal["pebble"])

    # Right-aligned exact width column via twinx (grid explicitly disabled!)
    ax_top_r = ax_top.twinx()
    ax_top_r.grid(False)
    ax_top_r.set_ylim(-0.56, n - 0.38)
    ax_top_r.set_yticks(ys)
    width_labels = [
        (r"\textbf{" + (f"$<${r[7]:.3f}" if r[5] else f"{r[7]:.3f}") + "}")
        if r[6] in ("hero", "aux", "rival")
        else (f"$<${r[7]:.3f}" if r[5] else f"{r[7]:.3f}")
        for r in rows
    ]
    ax_top_r.set_yticklabels(width_labels, fontsize=7.1)
    for sp in ax_top_r.spines.values():
        sp.set_visible(False)
    ax_top_r.tick_params(axis="y", length=0, pad=2.5)
    for idx, lbl in enumerate(ax_top_r.get_yticklabels()):
        k = rows[idx][6]
        if k == "hero":
            lbl.set_color(pal["hero_deep"])
            lbl.set_fontweight("bold")
        elif k == "aux":
            lbl.set_color("#484B84")
            lbl.set_fontweight("bold")
        elif k == "rival":
            lbl.set_color(pal["rival_deep"])
            lbl.set_fontweight("bold")
        elif k == "recent":
            lbl.set_color(pal["dark"])
        else:
            lbl.set_color(pal["pebble"])

    # Horizontal 'Width' header cleanly aligned with top milestone ticks
    ax_top.text(
        1.015, 1.015, "Width",
        transform=ax_top.transAxes,
        ha="left", va="bottom",
        fontsize=7.1, fontweight="bold", color=pal["dark"],
        clip_on=False,
    )

    ax_top.set_yticks(ys)
    row_lbls = [
        r"\textbf{" + r[1].replace("–", "--") + "}" if i >= len(rows) - 2 else r[1].replace("–", "--")
        for i, r in enumerate(rows)
    ]
    ax_top.set_yticklabels(row_lbls, fontsize=6.95)
    y_lbls = ax_top.get_yticklabels()
    y_lbls[-2].set_fontweight("bold")
    y_lbls[-2].set_color(pal["rival_deep"])
    y_lbls[-1].set_fontweight("bold")
    y_lbls[-1].set_color(pal["hero_deep"])

    ax_top.set_xlim(x_min_top, x_max_top)
    ax_top.set_ylim(-0.56, n - 0.38)
    ax_top.set_xticks([0.50, 0.54, 0.58, 0.62, 0.66])
    ax_top.set_xticklabels(["0.50", "0.54", "0.58", "0.62", "0.66"], fontsize=7.0)
    ax_top.tick_params(axis="y", length=0, pad=2.5)
    ax_top.tick_params(axis="x", length=2.2, pad=1.2)

    # Clearly separated 2-tier header: Title row ABOVE Legend row ABOVE Milestone row
    handles = [
        Line2D([0], [0], marker="o", color="none", markerfacecolor=pal["dark"],
               markeredgecolor=pal["dark"], markersize=3.7, label="Lower"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor="white",
               markeredgecolor=pal["dark"], markeredgewidth=1.0, markersize=3.9, label="Strict"),
        Line2D([0], [0], marker="s", color="none", markerfacecolor=pal["dark"],
               markeredgecolor=pal["dark"], markersize=3.5, label="Upper"),
        Line2D([0], [0], marker="<", color="none", markerfacecolor=pal["pebble"],
               markeredgecolor=pal["pebble"], markersize=3.9, label="$< 2/3$"),
    ]
    ax_top.legend(
        handles=handles,
        loc="lower center",
        bbox_to_anchor=(0.48, 1.125),
        ncol=4,
        frameon=False,
        fontsize=7.1,
        handletextpad=0.14,
        columnspacing=1.05,
        borderpad=0.0,
        handlelength=0.85,
    )
    ax_top.set_title(r"a\ \ \ Binary error bounds", loc="left", pad=26.0, fontsize=7.8, fontweight="bold", color="#111111")

    # A separate row for each comparison avoids superposing two nearby endpoints.
    pale = "#F6F8FB"
    indigo = "#484B84"
    ax_bot.set_facecolor(pale)
    ax_bot.set_xlim(0.582, 0.665)
    ax_bot.set_ylim(-0.65, 3.65)
    ax_bot.set_axisbelow(True)
    ax_bot.grid(False)
    direct = macros["GFDimSepCleanExp"]
    gap = direct - g_hi
    assert gap == macros["GFDimSepCleanGap"] == Fraction(19609, 1000000)
    left, right = float(g_hi), float(direct)
    for y_sep in (0.5, 1.5, 2.5):
        ax_bot.axhline(y_sep, color=pal["grid"], lw=0.45, alpha=0.80, zorder=0)
    ax_bot.axvspan(left, right, color=pal["hero"], alpha=0.09, lw=0)
    halo = [pe.withStroke(linewidth=2.5, foreground="white")]
    ax_bot.annotate("", xy=(right, 1.48), xytext=(left, 1.48), zorder=3,
                    arrowprops=dict(arrowstyle="<->", color=pal["hero_deep"],
                                    lw=0.9, mutation_scale=7, shrinkA=0, shrinkB=0))
    ax_bot.text((left + right) / 2, 2.02, f"+{float(gap):.4f}",
                fontsize=7.0, fontweight="bold", ha="center", va="center",
                color=pal["hero_deep"], path_effects=halo, zorder=5)
    ax_bot.axvline(float(g_hi), color=pal["hero"], ls="--", lw=0.8, zorder=1)
    items = [
        (r"\textbf{Zou\ $\bullet$\ poly(\textit{T})}", "GFZouPolyFrac", pal["rival_deep"], "D", "0.64185"),
        (r"\textbf{Ours\ $\bullet$\ poly(\textit{T})}", "GFPolyBinFrac", pal["hero_deep"], "D", "0.60539"),
        (r"\textbf{Ternary\ $\bullet$\ direct}", "GFDimSepCleanExp", indigo, ">", "5/8"),
        (r"\textbf{Ternary\ $\bullet$\ refined}", "GFDimSepFullExp", indigo, ">", "0.63968"),
    ]
    ax_bot.set_yticks([3, 2, 1, 0])
    ax_bot.set_yticklabels([r[0] for r in items], fontsize=7.1)
    for row, ((name, key, clr, marker, label), tick) in enumerate(zip(items, ax_bot.get_yticklabels())):
        y, x = 3-row, float(macros[key])
        assert label == (str(macros[key]) if "/" in label else f"{x:.5f}")
        tick.set_color(clr)
        tick.set_fontweight("bold")
        label_right = key != "GFPolyBinFrac"
        ax_bot.plot(x, y, marker=marker, ms=5.5 if marker == "D" else 6.4,
                    mfc=clr, mec="white", mew=0.55, lw=0, zorder=4)
        ax_bot.annotate(label, (x, y), xytext=(6 if label_right else -6, 0),
                        textcoords="offset points", ha="left" if label_right else "right",
                        va="center", fontsize=7.3, fontweight="bold", color=clr,
                        path_effects=halo, zorder=5)
    ax_bot.tick_params(axis="y", length=0, pad=3.0)
    ax_bot.set_xticks([0.59, 0.61, 0.63, 0.65])
    ax_bot.set_xticklabels(["0.59", "0.61", "0.63", "0.65"], fontsize=7.1)
    ax_bot.tick_params(axis="x", length=2.0, pad=1.8)
    ax_bot.set_xlabel("Cumulative error exponent", fontsize=7.6, labelpad=2.0)
    ax_bot.set_title(r"b\ \ \ Forecast upper vs.\ ternary lower", loc="left",
                     pad=5.5, fontsize=7.7, fontweight="bold", color="#111111")
    for t in fig.findobj(mpl.text.Text):
        t.set_usetex(True)
        txt = t.get_text()
        if txt and t.get_fontweight() in ("bold", 700, "semibold", "heavy") and not txt.startswith(r"\textbf{"):
            t.set_text(r"\textbf{" + txt + "}")
    # Strip all metadata from generated PDF so zero Creator/Producer/Date leaks
    out_pdf = pps.save_fig(fig, "fig2_exponent_bracket", out_dir=out_dir, check_style=True)
    import fitz as _fitz
    _doc = _fitz.open(out_pdf)
    _doc.set_metadata({})
    _doc.save(out_pdf + ".clean", garbage=4, deflate=True)
    _doc.close()
    os.replace(out_pdf + ".clean", out_pdf)
    out_png = os.path.join(out_dir, "fig2_exponent_bracket_250dpi.png")
    fig.savefig(out_png, dpi=250)
    plt.close(fig)
    print(f"Saved {out_pdf} and {out_png} (width_red_chen={red_chen:.2f}%, width_red_zou={red_zou:.2f}%, 0 style issues)")
    return out_pdf


if __name__ == "__main__":
    out_dir = os.path.join(SCRIPT_DIR, "figures")
    build_fig2(out_dir=out_dir, theme="neutral")
