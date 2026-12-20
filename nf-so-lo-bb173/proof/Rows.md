# The twelve rows in the 173-state program

Take three independent raw natural numbers $a,b,c$. Every row requires $c>0$. Only the last row also requires $a>0$. Write $I(x,y)=(x+y)(x+y+1)+2x$ and $E(x,y)=I(x,y)+1$. The two constructors enumerate even and odd numbers, respectively. Equality $x\sim y$ is the atom $I(x,y)$ and $p\Rightarrow q$ is $E(p,q)$. The point operations have the following raw spellings.

$$
  f x=I(x,f),\qquad [x,y]=E(y,x),\qquad u=1,\qquad r=0,
  \qquad r_s(x)=0[x,s],\qquad H(x)=r_1(x).
$$

Define $D(i,j,t)=1[[j,i],t]$. The four special names store a witness map $Q$, a prefix map $K$, a sampling point $T$, and a storage point $L$.

$$
  Q(b)=[0,b+1],\quad K(b)=(b+1)\,0,\quad
  T(c)=[0,E(0,c)],\quad L(b)=[0,I(b,1)].
$$

In the table $h=H(c)$, $v=r_h(c)$, $q=b[c,Q(b)c]$ and $e=b[c,a]$. The first column gives the definition in Gate42.lean. The next column is the short label used in Argument.md. Each equality has the precise orientation in the binary program.

| Definition | Role | Formula |
|---|---|---|
| rA | L | $r_h(ah)\sim r_h(L(a))$ |
| rB | D | $1[r_b(1),[c,a]]\sim c$ |
| rC | M | $q\sim D(q,e,e)$ |
| rD | S | $H(c)\sim r_{H(T(c))}(c)$ |
| rE | G | $(c\sim a)\Rightarrow((b\sim a)\Rightarrow(b\sim c))$ |
| rF | R | $[r_b(c),r_b(ac)]\sim r_b([c,ac])$ |
| rG | T | $(b\sim c)\Rightarrow(a\sim D(b,c,a))$ |
| rH | K | $(ac)b\sim a(cb)$ |
| rI | P | $(b\sim c)\Rightarrow(K(b)a\sim[c,a])$ |
| rJ | E | $v\sim D(v,h,b)$ |
| rY | F | $[c,a]b\sim[cb,ab]$ |
| rP | B | $D(a,c,bc)\sim D(c,a,ba)$ |

For positive $a,c$, the previous B compared $D(a,c,ba)$ with $D(c,a,bc)$. Passing the payloads in the opposite order preserves the congruence argument, since T passes both payloads when $a\sim c$. In the simple quotient the constant functions give symmetry of $D$, so the two versions of B are equivalent. See reverseCollapse and collapse in Points.lean.

The program is regenerated independently in decoder/rules.py. Its postfix alphabet is A, B, C, Z, star and plus for $a,b,c,0,I$ and successor. For example $ac$ is CA followed by a star. The row labelled K expresses composition, while $K(b)$ in P is a raw prefix name.

## Realizing all raw names

Each name has a point and a unary map. They are assigned by recursion on its natural-number code. Pairing and application in the following clauses apply to these components.

* Raw 0 has point $z$ and map $r$. Raw 1 has point $w$ and map $u$. The equation $0=0\,0$ is respected since $r(z)=z$. The name $1=[0,0]$ is reserved.
* At a positive even name $f x$, the point is the map of $f$ applied to the point of $x$. If $x>0$ the map is composition of the two maps. If $x=0$ then $f=b+1$ for a unique $b$. The map at this slot prefixes the point of $b$. Row K only forces composition for a positive inner name, so it leaves this slot free.
* At $[c,a]$ with $c>0$ the point is the pair of points. The map is the pointwise pair of maps.
* At $[0,j]$ with $j>0$ the map is the witness map for the map of $j-1$. If $j=I(b,d)$ the point is the storage point for the map of $b$. If $j=E(d,b)$ the point is a sampling point for the point of $b$. For example, $I(0,1)=2$, so $L(0)=[0,2]=Q(1)$. This name carries the stored point for map 0 and the witness map for map 1.

The dependencies are on strictly smaller names. These clauses implement Upper.Realization.num in source/Upper.lean. The witness operation returns an input at which the value is least. Consequently $q$ is already attained in row M. This removes the separate attainment row used in the 182-state program.

In every occurrence requiring a genuine pair point the first raw field is positive. For example $ac$ in R is positive even for $a=0$. In F, $cb$ is positive even for $b=0$. The value of $ab$ could be zero there, which is harmless because $r(z)=z$. The two guards of B make both compared names positive. In T the guard on $c$ ensures that even a zero payload or a zero $b$ does not invoke a reserved pair in place of a genuine pair.

## From a simple quotient to the upper signature

In the quotient take $w$ to be the class of raw 1. Choose $z=H(w)$. The strict comparison in E at $w$ gives $z\ne w$. This $z$ is a projection tag by D. No tag lies in the range of pairing. A diagonal pair used as a tag would force $[x,y]=x$ for every $x,y$. An off-diagonal pair used as a tag would make the first projection constant, by independence of the payload. Either conclusion contradicts nontriviality and the projections of the derived ordered pair.

Modify the raw evaluator at $z$ to fix $z$, using the represented conditional. No evaluation on a pair changes. This yields the distinguished zero required in the reverse direction, even though the quotient itself used only positive names. See Equivalence.lean.
