// Adapted from R. Gutin’s NF130_Axiom_Search and NF_AxCount_136. See SOURCES.md.
#pragma once
#include "scan.h"
inline bool scanner(U bits){
 int j=0,q=25;
 for(int step=0;step<300;step++){
  if(j>=50||j<0)return false;
  bool b=bits>>(49-j)&1;
  switch(q){
  case 25:j++;if(!b)q=28;break;
  case 28:if(b)q=25,j++;else q=29,j--;break;
  case 29:if(b)q=31,j--;else j+=2;break;
  case 31:q=b?28:45;j--;break;
  case 45:if(b)q=65,j--;else q=25,j++;break;
  case 65:if(b)return j==40;j--;break;
  }
 }
 return false;
}
inline bool goodleaf(int k,U w,int n){
 static signed char memo[6][1<<22];
 if(n<1||n>=22||k<0||k>=V||w>=(1ull<<n))return false;
 int id=(1<<n)+w;
 auto&c=memo[k][id];
 if(c)return c==1;
 U tape=0b1001010011000101011ull|(w<<19);
 c=-1;
 for(int r:trailing[k]){
  if(!r)break;
  if(k==5&&(w>>(n-1)))r=2;
  int l=31-__builtin_clz(r);
  if(19+n+l>=49)return false;
  U z=tape | ((U(r)|(~0ull<<l))<<(19+n));
  if(!scanner(z))return false;
 }
 c=1;return true;
}
