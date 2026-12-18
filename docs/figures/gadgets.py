"""Draw the block and gadget diagrams with ReportLab."""
from reportlab import rl_config
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
rl_config.useA85 = False
navy='#132D47'
green='#006E67'
red='#9E481F'
gray='#536A7F'
def begin(name,h):
    global c,H
    c=canvas.Canvas(name+'.pdf',pagesize=(460,h))
    H=h
def edge(x,y,X,Y,color=navy,sw=1.25,dash=False):
    c.setStrokeColor(HexColor(color));c.setLineWidth(sw)
    c.setDash([3,2] if dash else [])
    c.line(x,H-y,X,H-Y)
def dot(x,y,color=navy,r=4):
    c.setFillColor(HexColor(color));c.circle(x,H-y,r,stroke=0,fill=1)
def lab(x,y,s,color=navy,sz=10,b=''):
    c.setFont('Helvetica'+b,sz);c.setFillColor(HexColor(color));c.drawCentredString(x,H-y,s)
begin('block',142)
for x in (42,136,230,324,418):
    if x<418:edge(x,65,x+94,65)
for x in (42,230,418):
    edge(x,65,x,25,red,1.8)
    dot(x,25,red,2.5)
    lab(x,15,'port',red,9,'-Bold')
for x in (136,324):
    for y in (34,):
        for a in (-13,13):
            edge(x,65,x+a,y,green,1.4)
    lab(x,90,'2 stubs',gray,8)
    lab(x,100,'at this vertex',gray,8)
for x,r in [(42,-1),(42,1),(230,0),(418,-1),(418,1)]:
    u=x+21*r
    edge(x,65,u,102)
    for d in (-14,0,14):edge(u,102,u+d,125-abs(d)/2,green,1.4)
    dot(u,102)
for x in (42,136,230,324,418):
    dot(x,65)
for x,l in zip((42,136,230,324,418),('A1','C1','A2','C2','A3')):
    lab(x+17 if l[0]=='A' else x+24,57,l,navy,9,'-Bold')
c.save()
begin('gadgets',123)
lab(70,11,'Checker pair',navy,10,'-Bold')
for y in (36,86):
    edge(40,61,55,y,red,1.6)
    edge(55,y,85,y,red,1.6)
    edge(85,y,100,61,red,1.6)
    for x in (55,85):
        dot(x,y)
for x,X,s in [(40,9,'+'),(100,131,'-')]:
    for y in (40,82):
        edge(x,61,X,y,green,1.5)
    lab(x,49,s,navy,13,'-Bold')
    dot(x,61)
lab(70,110,'Six-cycle',gray,9)
lab(218,11,'Metric equation',navy,10,'-Bold')
lab(382,11,'Graphic equation',navy,10,'-Bold')
for x in [204,365]:
    for y in (29,61,93):
        edge(x-18,y,x-49,y,green,1.5)
        edge(x-18,y,x+28,61,navy,1.1)
    if x==365:
        edge(x-18,29,x-18,93)
        c.setLineWidth(1.15);c.setStrokeColor(HexColor(navy))
        c.bezier(x-18,H-29,x-48,H-31,x-48,H-91,x-18,H-93)
    else:
        lab(x+19,41,'1/2',navy,9)
    edge(x+28,61,x+75,61,red,2.0)
    for y in (29,61,93):dot(x-18,y)
    dot(x+28,61)
    if x == 365:
        for i in range(1,5):
            dot(x+28+9.4*i,61,navy,2.7)
        lab(x+54,50,'Stem',red,9,'-Bold')
    else:
        lab(x+54,53,'2',red,10,'-Bold')
lab(219,110,'Star with half-unit arms',gray,9)
lab(382,110,'Unit complete graph',gray,9)
c.save()
begin('sub',143)
lab(109,12,'Eight-vertex checker',navy,11,'-Bold')
lab(354,12,'Six-vertex equation',navy,11,'-Bold')
def draw(ps,es,dirs,ls,stem):
    for i,j in es:edge(*ps[i],*ps[j])
    for i,(dx,dy) in enumerate(dirs):
        x,y=ps[i]
        edge(x,y,x+dx,y+dy,red if stem and i==3 else green,1.7)
    for i,(x,y) in enumerate(ps):
        dot(x,y)
        lab(x+ls[i][0],y+ls[i][1],str(i),navy,10,'-Bold')
draw([(55,38),(165,109),(55,109),(165,38),(55,73.5),(110,109),(110,38),(165,73.5)],
 [(0,4),(4,2),(2,5),(5,6),(6,3),(3,7),(7,1),(0,6),(1,5)],
 [(-32,0),(32,0),(-32,0),(32,0)],
 [(0,-10),(0,17),(0,17),(0,-10),(-12,3),(0,17),(0,-10),(12,3)],False)
draw([(290,38),(290,109),(354,73.5),(421,73.5),(354,109),(354,38)],
 [(0,1),(0,5),(1,4),(2,4),(2,5),(3,4),(3,5)],
 [(-30,0),(-30,0),(-37,0),(30,0)],
 [(0,-10),(0,17),(-11,-8),(9,-8),(0,17),(0,-10)],True)
c.save()
