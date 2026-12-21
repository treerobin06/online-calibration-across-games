"""Independent numerical and pagination checks on the compiled deliverable."""
from fractions import Fraction as Q
from pathlib import Path
import csv, hashlib, json, re
import fitz

root=Path(__file__).resolve().parents[1]
def read(file):
    return (root/file).read_text(encoding='utf-8')
def record(file):
    return json.loads(read(file))
def check(test,reason):
    if not test:
        raise ValueError(reason)

tex=read("main.tex")
macros=dict(re.findall(r'\\newcommand\{\\GF([A-Za-z]+)\}\{(.*)\}',read('macros_v2.tex')))
def v(name):
    return Q(macros[name])
def rounded(exact,name):
    display=macros[name].replace(r'\%','')
    unit=Q(1,10**len(display.split('.')[1]))
    check(abs(exact-Q(display))<=unit/2, (name,display,str(exact)))
g0,g1=v('gLoFrac'),v('gHiFrac')
for side in ('Lo','Hi'):
    s=v('s'+side+'Frac')
    check((1+s)/(2+s)==v('g'+side+'Frac'),side)
for stem in ('gLo','gHi','sLo','sHi','PolyBin','PolyLTwo','PolyKThree','ZouPoly'):
    rounded(v(stem+'Frac'),stem+'Dec')
for stem in ('DimSepElem','DimSepFull','KFour','KFive','KSix'):
    rounded(v(stem+'Exp'),stem+'Dec')
rounded(v('WallTwoLevelOSixteen'),'WallTwoLevelDec')
rounded(v('WallMOneTernary'),'WallMOneDec')
check(g0>Q(4,7) and g1<Q(8,13),'landmarks')
check(Q(macros['gLoOut'])<g0 and g1<=Q(macros['gHiOut']),'outward endpoints')
csvrows={r['key']:r for r in csv.DictReader(read('data/fig2_exponent_bracket.csv').splitlines())}
def interval(name):
    r=csvrows[name]
    return Q(r['lo']),Q(r['hi'])
check(interval('ours')==(g0,g1) and csvrows['ours']['open_lower']=='yes','figure endpoints')
rounded(g1-g0,'WidthDec')
for x in ('chen','zou'):
    lo,hi=interval(x)
    reduction=100*(1-(g1-g0)/(hi-lo))
    rounded(reduction,'WidthVs'+x.capitalize()+'Pct')
    print('Width reduction vs',x,float(reduction))
s=v('sHiFrac')
for r,key in [(1,'PolyBinFrac'),(2,'PolyLTwoFrac')]:
    check((r+1)*(1+s)/(1-s+r*(r+2)*(1+s))==v(key),key)
check(v('PolyBinFrac')==g1,'compiler gap')
check(1-1/(3+v('PolyKGenOffset'))==v('PolyKThreeFrac')<Q(74,100),'K3')
check(Q(36,13)/v('VThreeThree')==v('BThreeVThreeRatio'),'ternary value ratio')
check(v('DimSepCleanExp')-g1==v('DimSepCleanGap'),'clean gap')
for name in ('Clean','Full'):
    gap=v('DimSep'+name+'Exp')-g1
    rounded(gap,'DimSep'+name+'GapDec')
    print(name,'separation',gap,'=',float(gap))
powers=[v(i+'Exp') for i in ('DimSepClean','DimSepElem','DimSepFull','KFour','KFive','KSix')]
check(all(a<b for a,b in zip(powers,powers[1:])),'dimension ordering')
cfg=record('certificates/board/compiler_certificate.json')
live=record('verification/board.log')
check(live['status']=='PASS','board')
check(hashlib.sha256((root/'certificates/board/inputs/best.json').read_bytes()).hexdigest()==cfg['source_sha256']==live['sha256'],'upper hash')
for name,field in [('binary','PolyBinFrac'),('outer2','PolyLTwoFrac'),('K3','PolyKThreeFrac')]:
    check(Q(live['paid_tree'][name])==Q(cfg['claimed'][name])==v(field),field)
check(Q(record('verification/retune.log')['cases']['1']['rooted'])==v('PolyBinRetunedFrac')<g1,'retuning')
check(sum([179708,3614,1480,1277,2201,26113,23814])==int(macros['UpperLeaves'].replace('{,}','')),'leaf count arithmetic')
check(len(re.findall(r'\\begin\{theorem\}',tex))==3,'theorems')
check(len(re.findall(r'\\section\{',tex))==6,'body sections')
abstract=tex.split(r'\begin{abstract}')[1].split(r'\end{abstract}')[0]
count=len(re.findall(r'\d+(?:\.\d+)?',abstract))
conclusion=tex.split(r'\section*{Conclusion}')[1].split(r'\clearpage')[0]
wc=len(conclusion.split())
check(count<=6 and 150<=wc<=350,(count,wc))
print('Abstract numeric tokens', count,'Conclusion words',wc)
doc=fitz.open(root/'main.pdf')
pages=[p.get_text() for p in doc]
for label,n in [('Conclusion',8),('Limitations',8),('Impact Statement',9),('AI Disclosure Statement',9),('References',9),('Appendix Roadmap',10)]:
    found=[i+1 for i,s in enumerate(pages) if label in s.splitlines()]
    check(found==[n],(label,found))
print('Total pages',len(pages),'body 1–8, statements and references 9, appendices from 10')
end=max(w[3] for w in doc[7].get_text('words') if w[0]>306 and w[1]<730)
check(685<end<720 and 'question.' in pages[7],('right column end',end))
print('Final body baseline region ends at',round(end,2),'pt')
check(doc.metadata['author']=='Anonymous Authors','metadata')
check(not re.search(r'undefined|Overfull \\[hv]box',read('main.log'),re.I),'TeX warnings')
fonts=fitz.open(root/'figures/fig2_exponent_bracket.pdf')
font_info=[(font[2], font[3].split('+')[-1]) for font in fonts[0].get_fonts()]
check(font_info and all(ft=='Type1' for ft,_ in font_info), f'non-Type1 fonts in Fig 2: {font_info}')
print('PASS numerical, source, PDF and figure checks')
