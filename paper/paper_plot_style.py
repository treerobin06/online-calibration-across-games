"""Shared 1:1 publication plotting helper (SSOT for paper-figure skill; globally importable via .pth).
CRAFT_STYLE_CANON_VERSION = "publication-20261220"

Enforces Nature / Distill / Wilke / Rougier defaults at generation time:
- Venue-aware exact 1:1 physical print widths via VENUES ('acmart', 'icml', 'acl', 'neurips') + compact Nature heights
- Dual theme SSOT: theme="neutral" (double-blind default, B1 DeepMind Cool Analogous: Editorial Blue #2A62B6,
  WCAG 5.96, |dL*|=24.7 vs cool silver ctx / 44.3 vs light + Deep Teal #27869A + Slate Indigo #6468AD + sparing
  Soft Rose #B8646A for failure contrast) and opt-in theme="green" (arXiv / Camera-Ready: Deep Ocean Teal #0F6D72,
  WCAG 6.09, + Muted Rose #B85D63); per-figure theme isolation (never mutates global state)
- Retires dated vivid orange/cobalt clash (#C2410C + #0B5394) and low-contrast legacy #009E73 (WCAG 3.42)
- Zero markers on dense lines by default; high-baseline bar circuit breaker; panel_label & direct_label
"""
from __future__ import annotations

import math
import os
from typing import Sequence

import matplotlib
import matplotlib.colors as mcolors
import matplotlib.pyplot as plt
from matplotlib.collections import Collection
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
from matplotlib.text import Annotation, Text

CRAFT_STYLE_CANON_VERSION = "publication-20261220"

# Exact 1:1 (single_col_in, double_col_in) print widths by venue family
VENUES: dict[str, tuple[float, float]] = {
    "acmart": (3.35, 6.95),   # SIGMOD / KDD / PVLDB / SIGIR (col 3.33in, text 7.0in)
    "icml": (3.25, 6.75),     # ICML (text 6.75in, col sep 0.25in -> col 3.25in)
    "acl": (3.03, 6.30),      # ACL / EMNLP / NAACL (col 7.7cm, text 16.0cm)
    "neurips": (5.50, 5.50),  # NeurIPS / ICLR single-column (text 5.5in)
}
COL_SINGLE, COL_DOUBLE = VENUES["acmart"]
HEIGHT_SINGLE = 2.30
HEIGHT_DOUBLE = 2.05
FONT_SIZE = 8.5

# Dual-theme perceptual palettes (B1 DeepMind Cool Analogous default: hero WCAG 5.96 vs white,
# |dL*|=24.7 vs cool silver ctx, |dL*|=44.3 vs pale silver light; rival uses sparing soft rose + dashed linestyle)
THEMES: dict[str, dict[str, str]] = {
    "neutral": {  # Default for double-blind submission (B1 DeepMind Editorial Blue + Cool Silver, zero orange clash)
        "hero": "#2A62B6",
        "hero_deep": "#1E4A8F",
        "rival": "#B8646A",
        "rival_deep": "#8C4248",
        "aux": "#27869A",
        "aux2": "#6468AD",
        "dark": "#242B35",
        "mid": "#6E9AD4",
        "ctx": "#98A4B3",
        "pebble": "#8B95A3",
        "light": "#D3D9E2",
        "tint": "#EEF4FC",
        "grid": "#E2E6EC",
        "spine": "#111111",
    },
    "green": {  # Opt-in for arXiv named / Camera-Ready (Deep Ocean Teal + Muted Rose + Slate Plum)
        "hero": "#0F6D72",
        "hero_deep": "#0A4F53",
        "rival": "#B85D63",
        "rival_deep": "#853C41",
        "aux": "#5B4B8A",
        "aux2": "#6468AD",
        "dark": "#242B35",
        "mid": "#5FA8AB",
        "ctx": "#98A4B3",
        "pebble": "#8B95A3",
        "light": "#D3D9E2",
        "tint": "#EDF7F7",
        "grid": "#E2E6EC",
        "spine": "#111111",
    },
}

ACTIVE_THEME = "neutral"

# Semantic & backwards-compatible constants (B1 Editorial Blue SSOT; B2 5-color mineral fallback for >=5 curves)
HERO_BLUE = THEMES["neutral"]["hero"]
HERO_BLUE_DEEP = THEMES["neutral"]["hero_deep"]
HERO_ROSE = THEMES["neutral"]["rival"]
HERO_ROSE_DEEP = THEMES["neutral"]["rival_deep"]
HERO_VERM = HERO_ROSE  # Backwards-compatible alias (retired vivid #C2410C)
HERO_TEAL = THEMES["neutral"]["aux"]
HERO_INDIGO = THEMES["neutral"]["aux2"]
HERO_DARK = THEMES["neutral"]["dark"]
HERO_PLUM = HERO_INDIGO
CTX_MID = THEMES["neutral"]["mid"]
CTX_GRAY = THEMES["neutral"]["ctx"]
CTX_PEBBLE = THEMES["neutral"]["pebble"]
CTX_LIGHT = THEMES["neutral"]["light"]
BAR_PALETTE = (HERO_BLUE, CTX_GRAY, CTX_LIGHT, HERO_DARK)
B2_SERIES = ("#2A62B6", "#33887B", "#805A8D", "#BC5D62", "#B89658")  # Fallback ONLY for >=5 dense curves

_TAB10_HEX = {"#1f77b4", "#ff7f0e", "#2ca02c", "#d62728", "#9467bd", "#8c564b", "#e377c2", "#bcbd22", "#17becf"}
_LOW_CONTRAST_HEX = {"#009e73"}
_NEON_YELLOW_HEX = {"#fde737", "#fde725", "#f0e442", "#ffff00"}


def get_palette(theme: str | None = None) -> dict[str, str]:
    """Return color dict for the requested or active theme ('neutral' or 'green')."""
    key = (theme or ACTIVE_THEME).lower()
    if key not in THEMES:
        raise ValueError(f"Unknown theme {key!r}; expected one of {tuple(THEMES)}")
    return dict(THEMES[key])


def _pal(ax) -> dict[str, str]:
    fig = ax.figure
    root = getattr(fig, "figure", None) or fig
    return get_palette(getattr(root, "_pps_theme", None))


def set_theme(theme: str = "neutral") -> dict[str, str]:
    """Explicitly switch global default theme ('neutral' double-blind default; 'green' for arXiv/CR)."""
    global ACTIVE_THEME
    pal = get_palette(theme)
    ACTIVE_THEME = theme.lower()
    return pal


def apply_style(*, sans: bool = True, theme: str | None = None) -> None:
    """Apply publication publication rcParams (Arial/Helvetica + DejaVu Sans math fallback, #111 crisp axes, 8.0-8.6pt, subtle dashed grid)."""
    if theme is not None:
        set_theme(theme)
    rc = {
        "font.size": FONT_SIZE,
        "font.family": "sans-serif" if sans else "serif",
        "font.serif": ["Linux Libertine", "Times New Roman", "Times", "DejaVu Serif"],
        "font.sans-serif": ["Arial", "Helvetica", "DejaVu Sans"],
        "axes.labelsize": 8.4,
        "axes.titlesize": 8.6,
        "xtick.labelsize": 8.0,
        "ytick.labelsize": 8.0,
        "legend.fontsize": 7.8,
        "text.color": "#111111",
        "axes.labelcolor": "#111111",
        "xtick.color": "#111111",
        "ytick.color": "#111111",
        "axes.edgecolor": "#111111",
        "axes.linewidth": 0.75,
        "xtick.major.width": 0.65,
        "ytick.major.width": 0.65,
        "grid.color": "#E2E6EC",
        "grid.linestyle": "--",
        "grid.linewidth": 0.45,
        "grid.alpha": 0.65,
        "axes.prop_cycle": matplotlib.cycler(color=["#2A62B6", "#27869A", "#6468AD", "#B8646A", "#98A4B3", "#242B35"]),
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.axisbelow": True,
        "axes.grid": True,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "figure.dpi": 300,
        "savefig.dpi": 300,
        "mathtext.fontset": "dejavusans" if sans else "stix",
    }
    matplotlib.rcParams.update(rc)


def _venue_width(venue: str, double: bool) -> float:
    key = venue.lower()
    if key not in VENUES:
        raise ValueError(f"Unknown venue {venue!r}; expected one of {tuple(VENUES)}")
    return VENUES[key][1 if double else 0]


def _make_fig(
    width: float,
    height: float,
    nrows: int,
    ncols: int,
    sans: bool | None,
    theme: str | None,
    venue: str,
    kw: dict,
):
    get_palette(theme)  # validate without mutating global ACTIVE_THEME
    pal_key = (theme or ACTIVE_THEME).lower()
    apply_style(sans=True if sans is None else sans)
    kw.setdefault("layout", "constrained")
    fig, axes = plt.subplots(nrows, ncols, figsize=(width, height), **kw)
    fig._pps_theme = pal_key
    fig._pps_venue = venue.lower()
    return fig, axes


def fig_single(
    height: float = HEIGHT_SINGLE,
    nrows: int = 1,
    ncols: int = 1,
    *,
    sans: bool | None = None,
    theme: str | None = None,
    venue: str = "acmart",
    **kw,
):
    """Create a 1:1 single-column figure for venue ('acmart'|'icml'|'acl'|'neurips'); theme= is per-figure."""
    return _make_fig(_venue_width(venue, False), height, nrows, ncols, sans, theme, venue, kw)


def fig_column_tall(
    height: float = 2.45,
    nrows: int = 1,
    ncols: int = 1,
    *,
    sans: bool | None = None,
    theme: str | None = None,
    venue: str = "acmart",
    **kw,
):
    """Create a 1:1 tall single-column figure (publication: breaks full-width ribbon monotony; ideal for p1 teaser or inline insight)."""
    return _make_fig(_venue_width(venue, False), height, nrows, ncols, sans, theme, venue, kw)


def fig_double(
    height: float = HEIGHT_DOUBLE,
    nrows: int = 1,
    ncols: int = 1,
    *,
    sans: bool | None = None,
    theme: str | None = None,
    venue: str = "acmart",
    **kw,
):
    """Create a 1:1 double-column figure for venue ('acmart'|'icml'|'acl'|'neurips'); sans auto-on for >=3 panels."""
    return _make_fig(_venue_width(venue, True), height, nrows, ncols, sans, theme, venue, kw)


def hero(
    ax,
    x,
    y,
    *,
    color=None,
    ls: str = "-",
    lw: float = 1.9,
    marker=None,
    ms: float = 2.4,
    zorder: int = 4,
    **kw,
):
    """Plot primary focal curve ('Ours') using the figure's hero color by default."""
    col = _pal(ax)["hero"] if color is None else color
    return ax.plot(x, y, color=col, ls=ls, lw=lw, marker=marker, markersize=ms, zorder=zorder, **kw)


def rival(
    ax,
    x,
    y,
    *,
    color=None,
    ls: str = "--",
    lw: float = 1.5,
    marker=None,
    ms: float = 2.2,
    zorder: int = 3,
    **kw,
):
    """Plot primary competing/failure baseline using figure's orthogonal rival color + dashed line."""
    col = _pal(ax)["rival"] if color is None else color
    return ax.plot(x, y, color=col, ls=ls, lw=lw, marker=marker, markersize=ms, zorder=zorder, **kw)


def context(
    ax,
    x,
    y,
    *,
    color=None,
    ls: str = "--",
    lw: float = 1.0,
    alpha: float = 0.70,
    marker=None,
    ms: float = 2.0,
    zorder: int = 2,
    **kw,
):
    """Plot a muted context baseline curve."""
    col = _pal(ax)["ctx"] if color is None else color
    return ax.plot(x, y, color=col, ls=ls, lw=lw, alpha=alpha, marker=marker, markersize=ms, zorder=zorder, **kw)


def panel_label(ax, letter: str, title: str = "", *, pad: float = 4.5) -> None:
    """Bold lowercase panel label ('a', 'b', 'c') with concise declarative left-aligned title (publication #111)."""
    lbl = f"$\\mathbf{{{letter}}}$" + (f"  {title}" if title else "")
    ax.set_title(lbl, loc="left", pad=pad, fontsize=8.6, color="#111111")


def direct_label(
    ax,
    x: float,
    y: float,
    text: str,
    *,
    color=None,
    dx: float = 4.0,
    dy: float = 0.0,
    ha: str = "left",
    va: str = "center",
    fontsize: float = 7.6,
    weight: str = "bold",
    **kw,
):
    """Attach a color-matched direct label beside a curve endpoint (eliminates legend eye-tracking)."""
    col = _pal(ax)["hero"] if color is None else color
    return ax.annotate(
        text,
        xy=(x, y),
        xytext=(dx, dy),
        textcoords="offset points",
        color=col,
        ha=ha,
        va=va,
        fontsize=fontsize,
        fontweight=weight,
        **kw,
    )


def dodge(index: int, total: int, width: float = 0.14) -> float:
    """Symmetric tick-centered offset for unordered categorical axes ONLY (never continuous numeric x)."""
    return (index - (total - 1) / 2.0) * width


def annotate_delta(
    ax,
    xy: tuple[float, float],
    text: str,
    *,
    xytext: tuple[float, float] = (14.0, 10.0),
    textcoords: str = "offset points",
    color=None,
    fontsize: float = 7.2,
    weight: str = "bold",
    arrow: bool = True,
    **kw,
):
    """publication concise single-line key-contrast annotation (e.g., '×18.5' or '16/16 vs 0/16')."""
    col = _pal(ax)["hero_deep"] if color is None else color
    ap = dict(arrowstyle="-|>", lw=0.75, color=col, shrinkA=1.5, shrinkB=2.5) if arrow else None
    return ax.annotate(
        text,
        xy=xy,
        xytext=xytext,
        textcoords=textcoords,
        color=col,
        fontsize=fontsize,
        fontweight=weight,
        arrowprops=ap,
        **kw,
    )


def ref_line(
    ax,
    val: float,
    *,
    axis: str = "y",
    label: str = "",
    color=None,
    ls: str = "--",
    lw: float = 0.9,
    alpha: float = 0.85,
    fontsize: float = 6.8,
):
    """Draw a clean labeled reference line (threshold, nominal alpha, or parity)."""
    col = _pal(ax)["dark"] if color is None else color
    if axis == "x":
        ln = ax.axvline(val, color=col, ls=ls, lw=lw, alpha=alpha, zorder=2)
        if label:
            ax.annotate(label, xy=(val, 0.96), xycoords=("data", "axes fraction"), xytext=(3, 0),
                        textcoords="offset points", ha="left", va="top", fontsize=fontsize, color=col)
        return ln
    ln = ax.axhline(val, color=col, ls=ls, lw=lw, alpha=alpha, zorder=2)
    if label:
        ax.annotate(label, xy=(0.98, val), xycoords=("axes fraction", "data"), xytext=(0, 2.5),
                    textcoords="offset points", ha="right", va="bottom", fontsize=fontsize, color=col)
    return ln


def ci_band(ax, x, lo, hi, *, color=None, alpha: float = 0.16, zorder: int = 2, **kw):
    """Plot a soft confidence / IQR envelope behind a curve."""
    col = _pal(ax)["hero"] if color is None else color
    return ax.fill_between(x, lo, hi, color=col, alpha=alpha, linewidth=0.0, zorder=zorder, **kw)


def inset_zoom(ax, bounds: Sequence[float] = (0.55, 0.50, 0.42, 0.44), *, border_color=None):
    """Create a clean hairline inset zoom axes inside an existing panel."""
    col = _pal(ax)["spine"] if border_color is None else border_color
    iax = ax.inset_axes(list(bounds))
    for sp in iax.spines.values():
        sp.set_edgecolor(col)
        sp.set_linewidth(0.6)
    iax.tick_params(labelsize=6.5, length=2.0, width=0.5)
    return iax


def spotlight_row(
    ax,
    y: float,
    *,
    height: float = 0.92,
    kind: str = "hero",
    accent_frac: float = 0.015,
    x_left: float | None = None,
    zorder: float = 0.0,
):
    """Add a subtle spotlight row tint + crisp left-edge accent stripe (poster-grade row framing)."""
    from matplotlib.patches import Rectangle

    pal = _pal(ax)
    if kind == "hero":
        band_col, stripe_col = pal["tint"], pal["hero"]
    elif kind == "rival":
        band_col, stripe_col = "#FBF1F2", pal["rival"]
    else:
        band_col, stripe_col = "#F4F6F9", pal["pebble"]
    y0, y1 = float(y) - 0.5 * height, float(y) + 0.5 * height
    span = ax.axhspan(y0, y1, color=band_col, zorder=zorder, lw=0)
    x0, x1 = ax.get_xlim()
    xl = x0 if x_left is None else float(x_left)
    sw = max((x1 - x0) * accent_frac, 1e-9)
    stripe = ax.add_patch(
        Rectangle((xl, y0), sw, height, facecolor=stripe_col, edgecolor="none", zorder=zorder + 1.0)
    )
    return span, stripe


def corridor_funnel(
    ax,
    ys: Sequence[float],
    los: Sequence[float],
    his: Sequence[float],
    *,
    colors: Sequence[str] | None = None,
    alphas: Sequence[float] | None = None,
    edge_color: str | None = None,
    edge_ls: str = ":",
    edge_lw: float = 0.85,
    zorder: float = 1.0,
):
    """Shade consecutive interval polygons into a clean convergence corridor + dotted envelope."""
    from matplotlib.patches import Polygon

    pal = _pal(ax)
    n = min(len(ys), len(los), len(his))
    polys = []
    for i in range(n - 1):
        fcol = pal["pebble"] if colors is None else colors[min(i, len(colors) - 1)]
        falpha = 0.16 if alphas is None else float(alphas[min(i, len(alphas) - 1)])
        poly = Polygon(
            [(los[i], ys[i]), (his[i], ys[i]), (his[i + 1], ys[i + 1]), (los[i + 1], ys[i + 1])],
            closed=True,
            facecolor=fcol,
            edgecolor="none",
            alpha=falpha,
            zorder=zorder,
        )
        ax.add_patch(poly)
        polys.append(poly)
    ecol = pal["pebble"] if edge_color is None else edge_color
    if edge_ls and edge_lw > 0 and n >= 2:
        ax.plot(los[:n], ys[:n], color=ecol, ls=edge_ls, lw=edge_lw, alpha=0.85, zorder=zorder + 0.5)
        ax.plot(his[:n], ys[:n], color=ecol, ls=edge_ls, lw=edge_lw, alpha=0.85, zorder=zorder + 0.5)
    return polys


def flush_stop_cap(
    ax,
    x: float,
    y: float,
    *,
    half_h: float = 0.20,
    color=None,
    lw: float = 1.8,
    zorder: float = 6.0,
):
    """Draw a crisp vertical endpoint cap flush with a horizontal interval bar."""
    col = _pal(ax)["hero_deep"] if color is None else color
    return ax.plot(
        [x, x],
        [y - half_h, y + half_h],
        color=col,
        lw=lw,
        solid_capstyle="butt",
        zorder=zorder,
    )


def right_value_column(
    ax,
    ys: Sequence[float],
    labels: Sequence[str],
    *,
    header: str = "",
    colors: Sequence[str] | None = None,
    weights: Sequence[str] | None = None,
    fontsize: float = 6.9,
    pad: float = 2.5,
):
    """Attach a grid-free right-aligned value column (e.g. Width / Gain) via twinx with zero railroad lines."""
    pal = _pal(ax)
    ax_r = ax.twinx()
    ax_r.grid(False)
    ax_r.set_ylim(ax.get_ylim())
    ax_r.set_yticks(list(ys))
    ax_r.set_yticklabels(list(labels), fontsize=fontsize)
    for sp in ax_r.spines.values():
        sp.set_visible(False)
    ax_r.tick_params(axis="y", length=0, pad=pad)
    for idx, lbl in enumerate(ax_r.get_yticklabels()):
        if colors is not None and idx < len(colors) and colors[idx]:
            lbl.set_color(colors[idx])
        if weights is not None and idx < len(weights) and weights[idx]:
            lbl.set_fontweight(weights[idx])
    if header:
        ax.text(
            1.015,
            1.015,
            header,
            transform=ax.transAxes,
            ha="left",
            va="bottom",
            fontsize=fontsize,
            fontweight="bold",
            color=pal["dark"],
            clip_on=False,
        )
    return ax_r


def bar_or_dot(
    ax,
    labels: Sequence[str],
    values: Sequence[float],
    *,
    focal: str | None = None,
    bar_width: float = 0.62,
    high_baseline_ratio: float = 0.70,
    fmt: str = "%.1f",
):
    """Wilke Ch. 6/17 circuit breaker: solid y=0 bars normally; Cleveland horizontal dot plot if min/max > 0.70."""
    pal = _pal(ax)
    vals = [float(v) for v in values]
    pos = [v for v in vals if v > 0]
    colors = [pal["hero"] if (focal is not None and lbl == focal) else pal["light"] for lbl in labels]
    if len(pos) >= 2 and min(pos) / max(pos) > high_baseline_ratio:
        y_pos = list(range(len(labels)))
        lo, hi = min(vals), max(vals)
        pad = max((hi - lo) * 0.25, hi * 0.015)
        ax.hlines(y_pos, lo - pad * 0.6, vals, color=pal["light"], lw=1.2, zorder=1)
        dot_colors = [pal["hero"] if (focal is not None and lbl == focal) else pal["dark"] for lbl in labels]
        ax.scatter(vals, y_pos, c=dot_colors, s=20, zorder=3, edgecolors="white", linewidths=0.4)
        for y, v in zip(y_pos, vals):
            ax.text(v + pad * 0.14, y, fmt % v, va="center", ha="left", fontsize=7.2)
        ax.set_yticks(y_pos, labels)
        ax.set_xlim(lo - pad * 0.6, hi + pad * 1.15)
        ax.invert_yaxis()
        return "dot", None
    bars = ax.bar(labels, vals, color=colors, edgecolor="none", width=bar_width)
    fin = [v for v in vals if math.isfinite(v)] or [1.0]
    lo_b, hi_b = min(0.0, min(fin) * 1.16), max(0.0, max(fin) * 1.16)
    ax.set_ylim(lo_b, hi_b if hi_b > lo_b else 1.0)
    ax.bar_label(bars, fmt=fmt, padding=2.5, fontsize=7.2)
    return "bar", bars


def cmap_ylgnbu(lo: float = 0.04, hi: float = 0.85, n: int = 256):
    """Truncated Nature/Seaborn YlGnBu sequential colormap (ivory -> aqua -> ocean blue; zero neon yellow/black)."""
    import numpy as np
    base = plt.get_cmap("YlGnBu")
    return mcolors.LinearSegmentedColormap.from_list("pps_ylgnbu", base(np.linspace(lo, hi, n)))


def heatmap(
    ax,
    data,
    xlabels: Sequence[str] | None = None,
    ylabels: Sequence[str] | None = None,
    *,
    cmap=None,
    vmin: float | None = None,
    vmax: float | None = None,
    fmt: str | None = "{:.0f}",
    cell_lw: float = 0.9,
    white_text_frac: float = 0.72,
    text_fontsize: float = 6.5,
    colorbar: bool = False,
    **kw,
):
    """Pure-vector pcolormesh heatmap with airy YlGnBu default, 0.9pt white cell grid, and WCAG auto-contrast labels."""
    import numpy as np
    mat = np.asarray(data, dtype=float)
    nrows, ncols = mat.shape
    lo = float(np.nanmin(mat)) if vmin is None else float(vmin)
    hi = float(np.nanmax(mat)) if vmax is None else float(vmax)
    if hi <= lo:
        hi = lo + 1.0
    cm = cmap_ylgnbu() if cmap is None else cmap
    x_edges = np.arange(ncols + 1) - 0.5
    y_edges = np.arange(nrows + 1) - 0.5
    mesh = ax.pcolormesh(
        x_edges,
        y_edges,
        mat,
        cmap=cm,
        vmin=lo,
        vmax=hi,
        shading="flat",
        edgecolors="#FFFFFF",
        linewidth=cell_lw,
        **kw,
    )
    ax.set_xlim(-0.5, ncols - 0.5)
    ax.set_ylim(nrows - 0.5, -0.5)
    for sp in ax.spines.values():
        sp.set_visible(False)
    ax.tick_params(length=0)
    if xlabels is not None:
        ax.set_xticks(range(ncols))
        ax.set_xticklabels(list(xlabels), fontsize=6.6)
    if ylabels is not None:
        ax.set_yticks(range(nrows))
        ax.set_yticklabels(list(ylabels), fontsize=6.6)
    if fmt is not None:
        thresh = lo + white_text_frac * (hi - lo)
        for i in range(nrows):
            for j in range(ncols):
                v = mat[i, j]
                if not math.isfinite(v):
                    continue
                col = "#FFFFFF" if v >= thresh else HERO_DARK
                ax.text(j, i, fmt.format(v), ha="center", va="center", color=col, fontsize=text_fontsize, fontweight="bold")
    if colorbar:
        ax.figure.colorbar(mesh, ax=ax, fraction=0.046, pad=0.03)
    return mesh


def check(fig, *, min_font_pt: float = 6.5, strict: bool = False) -> list[str]:
    """Source-time sanity check: venue 1:1 width, >=6.5pt for EVERY visible text artist (left/right titles,
    fig.legend, fig.text, annotations, colorbars), and zero tab10 / broken #009E73 on lines, bars, scatters."""
    issues: list[str] = []
    w_in = float(fig.get_size_inches()[0])
    valid_widths = sorted({w for pair in VENUES.values() for w in pair})
    if not any(abs(w_in - vw) <= 0.35 for vw in valid_widths):
        issues.append(f"non-1:1 figure width {w_in:.2f}in (expected venue 1:1 width near {valid_widths})")
    for txt in fig.findobj(Text):
        s_txt = txt.get_text().strip()
        if s_txt and txt.get_visible():
            if float(txt.get_fontsize()) < min_font_pt:
                issues.append(f"tiny text '{s_txt[:16]}' ({txt.get_fontsize():.1f}pt < {min_font_pt}pt)")
            if any(tok in s_txt for tok in (">=", "<=", " in [", " in (")):
                issues.append(
                    f"ASCII math operator in '{s_txt[:32]}' (use true Unicode '≥'/'≤'/'∈' or mathtext)"
                )
    seen: set[str] = set()
    for art in fig.findobj(lambda a: isinstance(a, (Line2D, Patch, Collection))):
        if not art.get_visible():
            continue
        if isinstance(art, Line2D):
            cols = [art.get_color()]
        elif isinstance(art, Patch):
            cols = [art.get_facecolor()]
        else:
            cols = list(art.get_facecolor()) + list(art.get_edgecolor())
        for c in cols:
            try:
                hx = mcolors.to_hex(c).lower()
            except (ValueError, TypeError):
                continue
            kind = type(art).__name__
            if hx in _TAB10_HEX and f"tab10{hx}" not in seen:
                seen.add(f"tab10{hx}")
                issues.append(f"default tab10 color {hx} ({kind})")
            if hx in _LOW_CONTRAST_HEX and f"teal{hx}" not in seen:
                seen.add(f"teal{hx}")
                issues.append(f"low-contrast legacy teal {hx} ({kind}; WCAG 3.42, grayscale |dL*|=0.1; use theme hero)")
            if hx in _NEON_YELLOW_HEX and f"neon{hx}" not in seen:
                seen.add(f"neon{hx}")
                issues.append(f"neon yellow {hx} ({kind}; harsh on white canvas; use theme palette or cmap_ylgnbu)")
    for ax in fig.axes:
        sat_lines = 0
        for ln in ax.get_lines():
            if not ln.get_visible() or float(ln.get_linewidth() or 0.0) < 1.2:
                continue
            ls_norm = str(ln.get_linestyle() or "").strip().lower()
            if ls_norm in ("none", ""):
                continue  # Marker-only scatter/endpoint points are not spaghetti curves
            try:
                rgb = mcolors.to_rgb(ln.get_color())
            except (ValueError, TypeError):
                continue
            if (max(rgb) - min(rgb)) > 0.12 and (ln.get_alpha() is None or float(ln.get_alpha()) >= 0.75):
                sat_lines += 1
        if sat_lines >= 6:
            issues.append(f"spaghetti panel: {sat_lines} saturated curves on one axes (keep <=2-3 focal heroes, demote rest to context())")
        # publication Plot Gate: exempt concise numeric/endpoint data tags (<=22 chars, <=2 words or <=3 numeric/ratio tokens)
        # from text-clutter count while strictly blocking prose walls, pipe stat strings, ASCII minus, and excessive leader arrows.
        has_bars = len([p for p in ax.patches if p.get_visible()]) >= 3 and len(ax.get_lines()) <= 2
        inplot_nonempty: list[str] = []
        inplot_prose_or_long: list[str] = []
        leader_count = 0
        import re as _re

        def _is_concise_data_label(label_s: str) -> bool:
            if "\n" in label_s:
                return False
            plain = _re.sub(r"[\$\\{}]", "", label_s).strip()
            if not plain or len(plain) > 22:
                return False
            toks = plain.split()
            if len(toks) <= 2:
                return True
            if len(toks) <= 3 and _re.search(r"\d", plain):
                return True
            return False

        for txt in ax.texts:
            if not txt.get_visible():
                continue
            s_txt = txt.get_text().strip()
            if not s_txt:
                continue
            inplot_nonempty.append(s_txt)
            if not _is_concise_data_label(s_txt):
                inplot_prose_or_long.append(s_txt)
            if "|" in s_txt and len(_re.findall(r"\d+(?:\.\d+)?", s_txt)) >= 3:
                issues.append(
                    f"dashboard-style pipe stat string '{s_txt[:36]}' (replace pipe-packed metrics with clean direct annotation or caption)"
                )
            if "$" not in s_txt and _re.search(r"(?:^|[\s(\[])-\d+(?:\.\d+)?", s_txt):
                issues.append(
                    f"ASCII hyphen-minus number in '{s_txt[:32]}' (use true Unicode minus '−' or mathtext)"
                )
            if isinstance(txt, Annotation) and txt.arrow_patch is not None:
                leader_count += 1
                if "\n" in s_txt:
                    issues.append(
                        f"AI-slop multi-line leader callout '{s_txt.splitlines()[0][:24]}' (keep key-contrast annotations single-line)"
                    )
            if not has_bars and "\n" in s_txt and len([ln for ln in s_txt.splitlines() if ln.strip()]) >= 3:
                issues.append(
                    f"multi-line in-plot prose block '{s_txt.splitlines()[0][:24]}' (keep in-plot labels concise; move commentary to caption)"
                )
        if leader_count > 2:
            issues.append(
                f"too many leader-line annotations ({leader_count} in one axes; keep <=2 key-contrast callouts per panel)"
            )
        if not has_bars and (len(inplot_prose_or_long) >= 7 or len(inplot_nonempty) >= 18):
            issues.append(
                f"in-plot text clutter ({len(inplot_nonempty)} floating texts, {len(inplot_prose_or_long)} verbose/multi-line in one axes; keep clean & readable)"
            )
        # publication EVIDENCE_INK_PRESERVED: catch CI vertical intervals buried under scatter markers
        try:
            from matplotlib.collections import LineCollection, PathCollection
            import numpy as _np

            if fig.canvas is not None:
                fig.canvas.draw()
            dpi = float(fig.dpi or 72.0)
            px_to_pt = 72.0 / dpi
            v_bars: list[tuple[float, float, float, float]] = []
            h_caps: list[tuple[float, float, float]] = []
            for coll in ax.collections:
                if not coll.get_visible() or not isinstance(coll, LineCollection):
                    continue
                cz = float(coll.get_zorder())
                trans = coll.get_transform()
                for seg in coll.get_segments():
                    if len(seg) != 2:
                        continue
                    pts = trans.transform(_np.asarray(seg, dtype=float)) * px_to_pt
                    dx = abs(float(pts[1, 0] - pts[0, 0]))
                    dy = abs(float(pts[1, 1] - pts[0, 1]))
                    if dx <= 0.8 and dy >= 0.4:
                        v_bars.append((0.5 * float(pts[0, 0] + pts[1, 0]), min(float(pts[0, 1]), float(pts[1, 1])), max(float(pts[0, 1]), float(pts[1, 1])), cz))
                    elif dy <= 0.8 and 1.2 <= dx <= 16.0:
                        h_caps.append((0.5 * float(pts[0, 0] + pts[1, 0]), 0.5 * float(pts[0, 1] + pts[1, 1]), cz))
            scatters: list[tuple[float, float, float, float]] = []
            for coll in ax.collections:
                if not coll.get_visible() or not isinstance(coll, PathCollection):
                    continue
                offs = coll.get_offsets()
                if offs is None or len(offs) == 0:
                    continue
                szs = coll.get_sizes()
                lws = coll.get_linewidths()
                cz = float(coll.get_zorder())
                pts = coll.get_offset_transform().transform(_np.asarray(offs, dtype=float)) * px_to_pt
                for k in range(len(pts)):
                    s_val = float(szs[k % len(szs)]) if len(szs) else 20.0
                    lw_val = float(lws[k % len(lws)]) if len(lws) else 0.0
                    rad = 0.5 * math.sqrt(max(s_val, 0.0)) + 0.5 * lw_val
                    scatters.append((float(pts[k, 0]), float(pts[k, 1]), rad, cz))
            if v_bars and scatters:
                checked_bars = 0
                buried_bars = 0
                for bx, by0, by1, bz in v_bars:
                    overlapping = [sc for sc in scatters if sc[3] >= bz and abs(sc[0] - bx) <= (sc[2] + 1.0) and (by0 - sc[2] <= sc[1] <= by1 + sc[2])]
                    if not overlapping:
                        continue
                    checked_bars += 1
                    has_top_cap = any(cz > max(s[3] for s in overlapping) and abs(cx - bx) <= 2.5 and (abs(cy - by0) <= 1.2 or abs(cy - by1) <= 1.2) for cx, cy, cz in h_caps)
                    if has_top_cap:
                        continue
                    max_vis = max(
                        max(0.0, by1 - (sy + sr)) if (sy + sr) < by1 else 0.0
                        for _, sy, sr, _ in overlapping
                    )
                    max_vis_bot = max(
                        max(0.0, (sy - sr) - by0) if (sy - sr) > by0 else 0.0
                        for _, sy, sr, _ in overlapping
                    )
                    if max(max_vis, max_vis_bot) < 1.0:
                        buried_bars += 1
                if checked_bars >= 3 and buried_bars >= 3 and (buried_bars / checked_bars) >= 0.40:
                    issues.append(
                        f"CI intervals occluded by markers ({buried_bars}/{checked_bars} bars have <1.0pt visible beyond scatter radius; reduce marker s, lower marker zorder, or add zorder=5 end caps)"
                    )
        except Exception:
            pass
    if strict and issues:
        raise ValueError("paper_plot_style.check failed: " + "; ".join(issues))
    return issues


def save_fig(fig, stem: str, out_dir: str = "figures", *, check_style: bool = True) -> str:
    """Save 1:1 vector PDF with double-blind metadata stripped (never bbox='tight')."""
    if check_style:
        for warn in check(fig):
            print(f"[paper_plot_style WARN] {stem}: {warn}")
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, f"{stem}.pdf")
    fig.savefig(out_path, metadata={"Creator": None, "Producer": None, "CreationDate": None})
    return out_path


apply_style(sans=True, theme="neutral")
