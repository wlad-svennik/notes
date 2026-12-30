# The 130-symbol word

The seven rows now appear in the order \(L,G,U,K,D,F,X\). Only the generator row has new content. Its 25 letters are

    Z+Z*BC**A*C*BC*ZC*+*AC***

Write application by juxtaposition, associate to the left and use \(Hc = E(0,c)\). Write \(F\) for the interpretation of the term 1 and \(J\) for the interpretation of 0. The new generator equation is

\[
 (FJ)\,(bc)\,a\,c = (bc)\,(Hc)\,(ac).
\]

Replacing \(b\) by \(bc\) introduces two copies of the common substring BC*. This layout saves one decoder state despite the word growing by three letters.

## Recovering the unrestricted first argument

Fix positive terms \(d,a,c\). Substitute \(b = Kd\). The constant law gives \((Kd)c \simeq d\). Action congruence and argument congruence therefore give

\[
 (FJ)\,d\,a\,c
 \simeq (FJ)\,((Kd)c)\,a\,c
 \simeq ((Kd)c)\,(Hc)\,(ac)
 \simeq d\,(Hc)\,(ac).
\]

SelfRules.lean proves both congruences before using the generator law. The positivity hypothesis on \(a\) enters the first transport. Every use of this law supplies a positive representative.

## The range argument

In the quotient the positive representative \(j\) of 0 satisfies \(1j \simeq 1\,0\) by NewCount.transport. Thus the starting point for the range argument is \(FJ\). Set \(f(x)=Fx\) and \(r(x)=xJ\). The cancellation law \(r(f(f(x)))=f(x)\) is unchanged. The initial chain is

\[
 r(f(J))=K\,\mathrm{id},\qquad
 r(K\,\mathrm{id})=\mathrm{id},\qquad
 r(\mathrm{id})=J,\qquad r(J)=J.
\]

The existing gap lemma accepts any initial input. Applying it at \(J\) gives the same enhanced quotient needed by the counting readback. In the converse direction, CompactCount.make already proves \(FF=\mathrm{gen}\) and \(FJ=\mathrm{gen}\). The second identity gives the new generator equation by the algebra's action law.

## Machine interface

The final \(X\) row and its omission at \(a=0\) are unchanged. The first two saved rows at a block boundary are now \(F,D\), where \(F\) here denotes action congruence. Both still contain \(c\), which supplies the two bounds in TinyCache142.fresh_cache. The initial stack exposes the action congruence row, and Actions133.horn follows the new order.
