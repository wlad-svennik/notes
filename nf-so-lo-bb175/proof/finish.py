from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import io,fitz,sys
from PIL import Image
for variant,code in [('bold','700Bold'),('regular','400Regular')]:
 pdfmetrics.registerFont(TTFont(variant,'/usr/share/fonts/truetype/artifacts/lato/Lato_'+code+'.ttf'))
pdf=fitz.open('Measured.pdf')
assert len(pdf)==14,len(pdf)
W,H=pdf[0].rect.width,pdf[0].rect.height
packet=io.BytesIO()
c=canvas.Canvas(packet,pagesize=(W,H))
ink='#162E43'; slate='#485E72'; teal='#056854'; rule='#C8D6D9'
T=[]
for no,page in enumerate(pdf,1):
 y=H-40
 c.setFillColor(HexColor(teal));c.rect(68,y-1,3.2,9,fill=1,stroke=0)
 c.setFont('bold',8.6);c.drawString(78,y,'R. GUTIN')
 c.setFillColor(HexColor(slate));c.setFont('regular',9)
 c.drawRightString(W-68,y,'NF + SO + LO     /     175 working states')
 c.setStrokeColor(HexColor(rule));c.setLineWidth(.6)
 c.line(68,y-12,W-68,y-12)
 c.line(68,55,W-68,55)
 c.setFont('regular',8.7);c.drawString(68,37,'Binary Turing machines     /     20 December 2026')
 c.setFillColor(HexColor(teal));c.setFont('bold',9)
 c.drawRightString(W-68,37,f'{no:02d}   /   {len(pdf)}')
 c.showPage()
 header=[b[4] for b in page.get_text('blocks') if b[1]<138]
 title=' '.join(header[1].splitlines())
 T.append([1,title,no])
c.save(); overlay=fitz.open(stream=packet.getvalue(),filetype='pdf')
for i,p in enumerate(pdf):
 p.show_pdf_page(p.rect,overlay,i)
pdf.set_toc(T)
pdf.set_metadata(dict(title='A 175-state candidate for NF + SO + LO',author='R. Gutin',subject='The witness calculus and its measured interpretation',keywords='New Foundations, combinatory logic, binary Turing machine'))
pdf.save('NF_SO_LO_175.pdf',garbage=4,deflate=True)
out=Image.new('RGB',(4*225,4*320),'#ccd5da')
for i,p in enumerate(pdf):
 pix=p.get_pixmap(matrix=fitz.Matrix(1.30,1.30))
 im=Image.frombytes('RGB',(pix.width,pix.height),pix.samples)
 im.save(f'check{i+1}.png')
 im.thumbnail((220,315));out.paste(im,(225*(i%4),320*(i//4)))
out.save('proof.png')
print('Saved',len(pdf),'pages')
