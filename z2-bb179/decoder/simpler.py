import resynth
from pathlib import Path
def choices(mode):
    rows=resynth.choices(mode%10)
    if (mode//10)%2:rows[15]=('fixed',['ZZ+*Z+*','Z+ZZ+**'])
    if mode>=20:
        rows[0]=('prefix',['ZCZ**+A*CA*+*','ZCZ**+B*CB*+*','CA*+ZCZ**+A**','CB*+ZCZ**+B**'])
        del rows[4]
    if mode>=40:
        rows[-1]=('suffix',['ZZC*+*+A*AC*+*'])
    return rows
if __name__=='__main__':
 for i in (50,52):
  rows=choices(i)
  Path(f'choice{i}').write_text(''.join(' '.join(r)+'\n' for k,r in rows))
