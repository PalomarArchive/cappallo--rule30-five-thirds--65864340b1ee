module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d3052 (a b f2 g t2 w : Nat)
  (h0 : ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) < (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))
  (h1 : ((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))))) : False := by
  omega


theorem d3054 (a b d f2 g t2 t5 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : (a+(b+(a+b+a)) ≤ f2))
  (h3 : ((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ≤ t5))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : (b < w+g))
  (h6 : (3*(((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))+t5+2*(((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))+t5) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))+t5)+2*(((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2)))))) : False := by
  omega


theorem d3056 (a b d f2 g t2 t5 w : Nat)
  (h0 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h1 : ((((b+(b+(a+b+a))+t2))) ≤ t5))
  (h2 : ((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+t5 < (((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2)))))
  (h3 : ((b+(a+b+a)) ≤ t2))
  (h4 : (a+(b+(a+b+a)) ≤ f2))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : (b < w+g)) : False := by
  omega


theorem d3058 (a b d f2 g t2 w : Nat)
  (h0 : (a+(b+(a+b+a)) ≤ f2))
  (h1 : (3*(((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2)))+2*(((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((b+(b+(b+(a+b+a))+t2))) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))
  (h2 : (b < w+g))
  (h3 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2)) : False := by
  omega


theorem d3060 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (a+(b+(a+b+a)) ≤ f2))
  (h2 : (3*(((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2)))+2*(((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((b+(b+(b+(a+b+a))+t2))) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))
  (h3 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2)) : False := by
  omega


theorem d3062 (a b d f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (b < w+g))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (f2+(b+(b+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))))
  (h4 : (a+(b+(a+b+a)) ≤ f2))
  (h5 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2)))) : False := by
  omega


theorem d3064 (a b d f2 g t2 t3 w : Nat)
  (h0 : ((b+(a+b+a)) ≤ t2))
  (h1 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h2 : (g < w))
  (h3 : (3*(((w+g+a))+t2)+t3+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+t3) < 2*(b+(b+(a+b+a))+t2) ∨ 3*((((w+g+a))+t2)+t3)+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)+f2)))
  (h4 : (w < b))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : (b < w+g))
  (h7 : ((b+(b+(a+b+a))+t2) ≤ t3))
  (h8 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h9 : (f2 ≤ a+t2)) : False := by
  omega


theorem d3066 (a b d f2 g t2 t3 w : Nat)
  (h0 : ((b+(a+b+a)) ≤ t2))
  (h1 : ((b+(b+(a+b+a))+t2) ≤ t3))
  (h2 : (g < w))
  (h3 : (w < b))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : (f2 ≤ a+t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (3*(((w+g+a))+t2)+t3+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+t3) < 2*(b+(b+(a+b+a))+t2) ∨ 3*((((w+g+a))+t2)+t3)+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)+f2)))
  (h8 : ((w+g+a) < (a+b+a)))
  (h9 : (b < w+g)) : False := by
  omega


theorem d3068 (a b d f2 g t2 t3 w : Nat)
  (h0 : (b ≤ t3))
  (h1 : (f2 ≤ a+t2))
  (h2 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h3 : (w < b))
  (h4 : (g < w))
  (h5 : (3*(((w+g+a))+t2)+t3+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+t3) < 2*(b+(b+(a+b+a))+t2) ∨ 3*((((w+g+a))+t2)+t3)+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)+f2)))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : ((w+g+a) < (a+b+a)))
  (h8 : (b < w+g)) : False := by
  omega


theorem d3070 (a b d f2 g t2 t3 w : Nat)
  (h0 : (f2 ≤ a+t2))
  (h1 : (3*(((w+g+a))+t2)+t3+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+t3) < 2*(b+(b+(a+b+a))+t2) ∨ 3*((((w+g+a))+t2)+t3)+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)+f2)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (b ≤ t3))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : (g < w))
  (h7 : (w < b))
  (h8 : (b < w+g)) : False := by
  omega


theorem d3072 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : (a+(b+(a+b+a)) ≤ f2))
  (h3 : (((((w+g+a))+t2)+f2) < (b+(b+(b+(a+b+a))+t2))))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (3*(((w+g+a))+t2)+f2+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+f2 < 2*(b+(b+(a+b+a))+t2))) : False := by
  omega


theorem d3074 (a b d f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (a+(b+(a+b+a)) ≤ f2))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (b < w+g))
  (h4 : (((((w+g+a))+t2)+f2+b) < (b+(b+(b+(a+b+a))+t2)+b)))
  (h5 : (3*(((w+g+a))+t2)+b+f2+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+b)+f2 < 2*(b+(b+(a+b+a))+t2))) : False := by
  omega


theorem d3076 (a b d f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (a+(b+(a+b+a)) ≤ f2))
  (h2 : (b < w+g))
  (h3 : (((((w+g+a))+t2)+f2+b) < (b+(b+(b+(a+b+a))+t2)+b)))
  (h4 : ((b+(a+b+a)) ≤ t2))
  (h5 : (3*(((w+g+a))+t2)+b+f2+2*(((d+a))+t2) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+b)+f2 < 2*(b+(b+(a+b+a))+t2))) : False := by
  omega


theorem d3078 (a b g w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : ((b+(a+b+a)) < ((w+g+a))+a)) : False := by
  omega


theorem d3081 (a b d g t2 w : Nat)
  (h0 : (w < b))
  (h1 : ((((b+(a+b+a)))+(b+(b+(a+b+a))+t2)) < 2*((((w+g+a))+t2))))
  (h2 : (0 < a))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h6 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d3083 (a b d g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h4 : ((((b+(a+b+a)))+(b+(b+(a+b+a))+t2)) < 2*((((w+g+a))+t2))))
  (h5 : (b < w+g))
  (h6 : (g < w)) : False := by
  omega


theorem d3085 (a b g t2 t3 w : Nat)
  (h0 : (b < w+g))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : (((b+(a+b+a)))+t3 < (((w+g+a))+t2)+a))
  (h4 : ((b+(b+(a+b+a))+t2) ≤ t3))
  (h5 : (g < w)) : False := by
  omega


theorem d3087 (a b d g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (b ≤ t2))
  (h2 : (3*(((w+g+a))+t2)+(b+(b+(a+b+a))+t2)+a+2*(((d+a))+t2) < 2*(((b+(a+b+a)))+(b+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+(b+(b+(a+b+a))+t2))+a < 2*(b+(b+(a+b+a))+t2))) : False := by
  omega


theorem d3089 (a b d g t2 w : Nat)
  (h0 : (b ≤ t2))
  (h1 : (3*(((w+g+a))+t2)+(b+(b+(a+b+a))+t2)+a+2*(((d+a))+t2) < 2*(((b+(a+b+a)))+(b+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+(b+(b+(a+b+a))+t2))+a < 2*(b+(b+(a+b+a))+t2)))
  (h2 : (b < w+g)) : False := by
  omega


theorem d3093 (a b d g w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : ((b+(b+(b+(b+(a+b+a))))) < 2*(((((w+g+a))+a)))))
  (h3 : (3*((w+g+a))+a+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*((w+g+a))+a < 2*(b+(a+b+a))))
  (h4 : (g < w)) : False := by
  omega


theorem d3095 (a b d g w : Nat)
  (h0 : (3*((w+g+a))+a+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*((w+g+a))+a < 2*(b+(a+b+a))))
  (h1 : (w < b))
  (h2 : ((b+(b+(b+(b+(a+b+a))))) < 2*(((((w+g+a))+a)))))
  (h3 : (g < w))
  (h4 : (a < b)) : False := by
  omega


theorem d3097 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : (b+(((b+(a+b+a)))) < ((((w+g+a))+a)))) : False := by
  omega


theorem d3099 (a b d g t4 w : Nat)
  (h0 : ((b+(b+(b+(a+b+a)))) ≤ t4))
  (h1 : (g < w))
  (h2 : ((b+(b+(b+(a+b+a)))) < 2*((((w+g+a))+a))))
  (h3 : (3*((((w+g+a))+a))+t4+2*((((d+a)))) < 2*(b+(b+(b+(b+(a+b+a))))) ∨ 3*(((((w+g+a))+a))+t4) < 2*(b+(b+(b+(a+b+a)))) ∨ 3*(((((w+g+a))+a))+t4)+2*((((d+a)))) < 2*(b+(b+(b+(b+(a+b+a))))+(((b+(a+b+a)))))))
  (h4 : (w < b))
  (h5 : (a < b)) : False := by
  omega


theorem d3101 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : (b+(((b+(a+b+a)))) < ((((w+g+a))+a)))) : False := by
  omega


theorem d3104 (a b g t4 w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : (a < b))
  (h3 : ((b+(b+(b+(a+b+a))))+t4 < ((((w+g+a))+a))+(((b+(a+b+a))))))
  (h4 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h5 : (b ≤ t4))
  (h6 : (((((b+(a+b+a))))+b+t4) < (((((w+g+a))+a))+t4) ∨ ((b+(b+(b+(a+b+a)))))+(b+(b+(b+(b+(a+b+a))))+t4) < (((((w+g+a))+a))+t4)+((((b+(a+b+a))))+b+t4))) : False := by
  omega


theorem d3106 (a b g t4 w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : (b ≤ t4))
  (h3 : (((((b+(a+b+a))))+b+t4) < (((((w+g+a))+a))+t4) ∨ ((b+(b+(b+(a+b+a)))))+(b+(b+(b+(b+(a+b+a))))+t4) < (((((w+g+a))+a))+t4)+((((b+(a+b+a))))+b+t4)))
  (h4 : (a < b))
  (h5 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h6 : ((b+(b+(b+(a+b+a))))+t4 < ((((w+g+a))+a))+(((b+(a+b+a)))))) : False := by
  omega


theorem d3108 (a b g t4 w : Nat)
  (h0 : (g < w))
  (h1 : (a < b))
  (h2 : ((b+(b+(b+(a+b+a))))+t4 < ((((w+g+a))+a))+(((b+(a+b+a))))))
  (h3 : (w < b))
  (h4 : (b ≤ t4))
  (h5 : (((b+(b+(b+(a+b+a)))))+((((b+(a+b+a))))+b+t4) < (((((w+g+a))+a))+t4))) : False := by
  omega


theorem d3110 (a b g t4 w : Nat)
  (h0 : (g < w))
  (h1 : (b ≤ t4))
  (h2 : (a < b))
  (h3 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h4 : ((b+(b+(b+(a+b+a))))+t4 < ((((w+g+a))+a))+(((b+(a+b+a))))))
  (h5 : (w < b))
  (h6 : (((((b+(a+b+a))))+b+t4) < (((((w+g+a))+a))+t4) ∨ ((b+(b+(b+(a+b+a)))))+(b+(b+(b+(b+(a+b+a))))+t4) < (((((w+g+a))+a))+t4)+((((b+(a+b+a))))+b+t4))) : False := by
  omega


theorem d3112 (a b g t4 w : Nat)
  (h0 : (w < b))
  (h1 : (g < w))
  (h2 : ((b+(b+(b+(a+b+a))))+t4 < ((((w+g+a))+a))+(((b+(a+b+a))))))
  (h3 : (a < b))
  (h4 : (((b+(b+(b+(a+b+a)))))+((((b+(a+b+a))))+b+t4) < (((((w+g+a))+a))+t4)))
  (h5 : (b ≤ t4)) : False := by
  omega


theorem d3114 (a b g t4 w : Nat)
  (h0 : (((b+(b+(b+(a+b+a)))))+((((b+(a+b+a))))+b+t4) < (((((w+g+a))+a))+t4)))
  (h1 : ((b+(b+(b+(a+b+a))))+t4 < ((((w+g+a))+a))+(((b+(a+b+a))))))
  (h2 : (a < b))
  (h3 : (b ≤ t4))
  (h4 : (g < w))
  (h5 : (w < b)) : False := by
  omega


theorem d3116 (a b g t4 w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : (((((b+(a+b+a))))+b+t4) < (((((w+g+a))+a))+t4))) : False := by
  omega


theorem d3118 (a b g t4 w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : (((((b+(a+b+a))))+b+t4) < (((((w+g+a))+a))+t4))) : False := by
  omega


theorem d3120 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : (b+(((b+(a+b+a)))) < ((((w+g+a))+a)))) : False := by
  omega


theorem d3122 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : (b+(((b+(a+b+a)))) < ((((w+g+a))+a)))) : False := by
  omega


theorem d3124 (a b g w : Nat)
  (h0 : ((((b+(a+b+a)))) < ((((w+g+a))+a))))
  (h1 : (w < b))
  (h2 : (g < w)) : False := by
  omega


theorem d3126 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : ((((b+(a+b+a))))+b < ((((w+g+a))+a)))) : False := by
  omega


theorem d3129 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : ((((b+(a+b+a)))+b) < ((((w+g+a))+a)) ∨ ((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))) < ((((w+g+a))+a))+(((b+(a+b+a)))+b)))
  (h2 : (((((w+g+a))+a)) < (b+(b+(b+(a+b+a)))))) : False := by
  omega


theorem d3131 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : ((((b+(a+b+a)))+b) < ((((w+g+a))+a)) ∨ ((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))) < ((((w+g+a))+a))+(((b+(a+b+a)))+b)))
  (h2 : (((((w+g+a))+a)) < (b+(b+(b+(a+b+a)))))) : False := by
  omega


theorem d3133 (a b g w : Nat)
  (h0 : (g < w))
  (h1 : ((b+(b+(b+(a+b+a)))) < 2*((((w+g+a))+a))))
  (h2 : (w < b))
  (h3 : (a < b))
  (h4 : (((b+(b+(a+b+a))))+(((b+(a+b+a)))+b) < ((((w+g+a))+a)))) : False := by
  omega


theorem d3135 (a b g w : Nat)
  (h0 : (((((w+g+a))+a)) < (b+(b+(b+(a+b+a))))))
  (h1 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h2 : ((((b+(a+b+a)))+b) < ((((w+g+a))+a)) ∨ ((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))) < ((((w+g+a))+a))+(((b+(a+b+a)))+b))) : False := by
  omega


theorem d3137 (a b g w : Nat)
  (h0 : ((b+(b+(b+(a+b+a)))) < 2*((((w+g+a))+a))))
  (h1 : (((b+(b+(a+b+a))))+(((b+(a+b+a)))+b) < ((((w+g+a))+a))))
  (h2 : (g < w))
  (h3 : (a < b))
  (h4 : (w < b)) : False := by
  omega


theorem d3139 (a b g w : Nat)
  (h0 : ((((b+(a+b+a)))+b) < ((((w+g+a))+a)) ∨ ((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))) < ((((w+g+a))+a))+(((b+(a+b+a)))+b)))
  (h1 : (((((w+g+a))+a)) < (b+(b+(b+(a+b+a))))))
  (h2 : ((((w+g+a))+a) < (b+(b+(a+b+a))))) : False := by
  omega


theorem d3141 (a b g w : Nat)
  (h0 : (a < b))
  (h1 : (((b+(b+(a+b+a))))+(((b+(a+b+a)))+b) < ((((w+g+a))+a))))
  (h2 : ((b+(b+(b+(a+b+a)))) < 2*((((w+g+a))+a))))
  (h3 : (w < b))
  (h4 : (g < w)) : False := by
  omega


theorem d3143 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : (g < w))
  (h2 : (((b+(b+(a+b+a))))+(((b+(a+b+a)))+b) < ((((w+g+a))+a))))
  (h3 : ((b+(b+(b+(a+b+a)))) < 2*((((w+g+a))+a))))
  (h4 : (a < b)) : False := by
  omega


theorem d3145 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : ((((b+(a+b+a)))+b) < ((((w+g+a))+a)))) : False := by
  omega


theorem d3147 (a b g w : Nat)
  (h0 : ((((b+(a+b+a)))+b) < ((((w+g+a))+a))))
  (h1 : ((((w+g+a))+a) < (b+(b+(a+b+a))))) : False := by
  omega


theorem d3149 (a b g w : Nat)
  (h0 : (b+((b+(a+b+a))) < (((w+g+a))+a)))
  (h1 : ((((w+g+a))+a) < (b+(b+(a+b+a))))) : False := by
  omega


theorem d3151 (a b d g t3 w : Nat)
  (h0 : (0 < b))
  (h1 : (3*(((w+g+a))+a)+t3+2*(((d+a))) < 2*(b+(b+(b+(a+b+a)))) ∨ 3*((((w+g+a))+a)+t3) < 2*(b+(b+(a+b+a))) ∨ 3*((((w+g+a))+a)+t3)+2*(((d+a))) < 2*(b+(b+(b+(a+b+a)))+((b+(a+b+a))))))
  (h2 : ((b+(b+(a+b+a))) ≤ t3))
  (h3 : (b < w+g))
  (h4 : ((b+(b+(a+b+a))) < 2*(((w+g+a))+a)))
  (h5 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d3153 (a b g w : Nat)
  (h0 : (b+((b+(a+b+a))) < (((w+g+a))+a)))
  (h1 : ((((w+g+a))+a) < (b+(b+(a+b+a))))) : False := by
  omega


theorem d3156 (a b g t3 w : Nat)
  (h0 : (g < w))
  (h1 : ((((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))+t3)) < 2*(((((w+g+a))+a)+t3))))
  (h2 : ((b+(b+(a+b+a)))+t3 < (((w+g+a))+a)+((b+(a+b+a)))))
  (h3 : (w < b))
  (h4 : (a < b)) : False := by
  omega


theorem d3158 (a b g t3 w : Nat)
  (h0 : (a < b))
  (h1 : (g < w))
  (h2 : ((((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))+t3)) < 2*(((((w+g+a))+a)+t3))))
  (h3 : (w < b))
  (h4 : ((b+(b+(a+b+a)))+t3 < (((w+g+a))+a)+((b+(a+b+a))))) : False := by
  omega


theorem d3160 (a b g t3 w : Nat)
  (h0 : (g < w))
  (h1 : (b < w+g))
  (h2 : (((b+(b+(a+b+a))))+(((b+(a+b+a)))+b+t3) < ((((w+g+a))+a)+t3)))
  (h3 : (0 < a))
  (h4 : (w < b)) : False := by
  omega


theorem d3162 (a b d g t3 t4 w : Nat)
  (h0 : (3*((((w+g+a))+a)+t3)+t4+2*((((d+a)))+t3) < 2*(((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))+t3)) ∨ 3*(((((w+g+a))+a)+t3)+t4) < 2*(b+(b+(b+(a+b+a)))+t3) ∨ 3*(((((w+g+a))+a)+t3)+t4)+2*((((d+a)))+t3) < 2*(((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))+t3)+(((b+(a+b+a)))+b+t3))))
  (h1 : (g < w))
  (h2 : ((b+(b+(b+(a+b+a)))+t3) ≤ t4))
  (h3 : ((((b+(a+b+a)))+b+t3) < ((((w+g+a))+a)+t3) ∨ ((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))+t3) < ((((w+g+a))+a)+t3)+(((b+(a+b+a)))+b+t3)))
  (h4 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h5 : ((b+(b+(a+b+a)))+t3 < (((w+g+a))+a)+((b+(a+b+a)))))
  (h6 : (w < b))
  (h7 : (a < b)) : False := by
  omega


theorem d3164 (a b g t3 w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (((b+(b+(a+b+a))))+(((b+(a+b+a)))+b+t3) < ((((w+g+a))+a)+t3)))
  (h4 : (b < w+g)) : False := by
  omega


theorem d3166 (a b g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (w < b))
  (h4 : (((b+(b+(a+b+a))))+(((b+(a+b+a)))+b+t3) < ((((w+g+a))+a)+t3))) : False := by
  omega


theorem d3168 (a b g t3 w : Nat)
  (h0 : ((((b+(a+b+a)))+b+t3) < ((((w+g+a))+a)+t3)))
  (h1 : ((((w+g+a))+a) < (b+(b+(a+b+a))))) : False := by
  omega


theorem d3170 (a b g t3 w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : ((((b+(a+b+a)))+b+t3) < ((((w+g+a))+a)+t3))) : False := by
  omega


theorem d3172 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : (b+((b+(a+b+a))) < (((w+g+a))+a))) : False := by
  omega


theorem d3174 (a b g w : Nat)
  (h0 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h1 : (b+((b+(a+b+a))) < (((w+g+a))+a))) : False := by
  omega


theorem d3176 (a b g w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : (((b+(a+b+a))) < (((w+g+a))+a))) : False := by
  omega


theorem d3178 (a b g w : Nat)
  (h0 : (((b+(a+b+a)))+b < (((w+g+a))+a)))
  (h1 : ((((w+g+a))+a) < (b+(b+(a+b+a))))) : False := by
  omega


theorem d3180 (a b g w : Nat)
  (h0 : (g < w))
  (h1 : ((b+(a+b+a)) < ((w+g+a))+a))
  (h2 : (w < b)) : False := by
  omega


theorem d3182 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(a+b+a)) < ((w+g+a))+a))
  (h2 : (g < w)) : False := by
  omega


theorem d3184 (a b d g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (3*(w+g+a)+t1+2*(d+a) < 2*(b+(a+b+a)) ∨ 3*((w+g+a)+t1) < 2*(a+b+a) ∨ 3*((w+g+a)+t1)+2*(d+a) < 2*(b+(a+b+a)+a)))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (0 < a))
  (h5 : (g < w))
  (h6 : ((a+b+a) ≤ t1)) : False := by
  omega


theorem d3186 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : ((a+b+a)+t1 < (w+g+a)+a))
  (h2 : (b ≤ t1))
  (h3 : (g < w)) : False := by
  omega


theorem d3188 (a b d g w : Nat)
  (h0 : (3*(w+g+a)+b+a+2*(d+a) < 2*(b+(a+b+a)) ∨ 3*((w+g+a)+b)+a < 2*(a+b+a)))
  (h1 : (b < w+g))
  (h2 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d3190 (a b d g w : Nat)
  (h0 : (b < w+g))
  (h1 : (3*(w+g+a)+b+a+2*(d+a) < 2*(b+(a+b+a)) ∨ 3*((w+g+a)+b)+a < 2*(a+b+a)))
  (h2 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d3192 (a b d g w : Nat)
  (h0 : (g+a < w))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (b < w+g))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b)) : False := by
  omega


end Five.Cuts.Elems
