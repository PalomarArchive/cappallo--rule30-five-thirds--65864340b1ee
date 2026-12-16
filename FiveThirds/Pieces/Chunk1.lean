module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d168 (a b d g t3 w : Nat)
  (h0 : (3*(((w+(g+a)+b))+t3)+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)+b+2*(((d+b))+t3) < 2*(((((a+b))+(b+(a+b)+b)))+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)) ∨ 3*((((w+(g+a)+b))+t3)+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3))+b < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)))
  (h1 : (b < w+g))
  (h2 : ((((a+b))) ≤ t3)) : False := by
  omega


theorem d172 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (3*((w+(g+a)+b))+b+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*((w+(g+a)+b))+b < 2*(((a+b))+(b+(a+b)+b))))
  (h2 : (w < b))
  (h3 : ((g+a) < w))
  (h4 : (((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))) < 2*(((((w+(g+a)+b))+b))))) : False := by
  omega


theorem d174 (a b d g w : Nat)
  (h0 : (w < b))
  (h1 : (((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))) < 2*(((((w+(g+a)+b))+b)))))
  (h2 : (0 < a))
  (h3 : (3*((w+(g+a)+b))+b+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*((w+(g+a)+b))+b < 2*(((a+b))+(b+(a+b)+b))))
  (h4 : ((g+a) < w)) : False := by
  omega


theorem d176 (a b g w : Nat)
  (h0 : ((((((a+b)))))+(((((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b))))
  (h1 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d178 (a b d g t5 w : Nat)
  (h0 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) ≤ t5))
  (h1 : (3*((((w+(g+a)+b))+b))+t5+2*((((d+b)))) < 2*((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))) ∨ 3*(((((w+(g+a)+b))+b))+t5) < 2*(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) ∨ 3*(((((w+(g+a)+b))+b))+t5)+2*((((d+b)))) < 2*((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))+(b+(a+b)+b)))))))
  (h2 : (0 < a))
  (h3 : ((g+a) < w))
  (h4 : (w < b))
  (h5 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < 2*((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d180 (a b g w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : ((((((a+b)))))+(((((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d183 (a b g t5 w : Nat)
  (h0 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5 < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b))))))
  (h1 : ((g+a) < w))
  (h2 : (0 < a))
  (h3 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h4 : (w < b))
  (h5 : ((((((a+b))))) ≤ t5))
  (h6 : (((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5) < (((((w+(g+a)+b))+b))+t5) ∨ ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))))+((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5) < (((((w+(g+a)+b))+b))+t5)+((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5))) : False := by
  omega


theorem d185 (a b g t5 w : Nat)
  (h0 : ((((((a+b))))) ≤ t5))
  (h1 : (0 < a))
  (h2 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h3 : (w < b))
  (h4 : (((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5) < (((((w+(g+a)+b))+b))+t5) ∨ ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))))+((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5) < (((((w+(g+a)+b))+b))+t5)+((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5)))
  (h5 : ((g+a) < w))
  (h6 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5 < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b)))))) : False := by
  omega


theorem d187 (a b g t5 w : Nat)
  (h0 : ((g+a) < w))
  (h1 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5 < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b))))))
  (h2 : (((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))))+((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5) < (((((w+(g+a)+b))+b))+t5)))
  (h3 : (w < b))
  (h4 : (0 < a))
  (h5 : ((((((a+b))))) ≤ t5)) : False := by
  omega


theorem d189 (a b g t5 w : Nat)
  (h0 : (0 < a))
  (h1 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5 < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b))))))
  (h2 : (w < b))
  (h3 : ((g+a) < w))
  (h4 : ((((((a+b))))) ≤ t5))
  (h5 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h6 : (((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5) < (((((w+(g+a)+b))+b))+t5) ∨ ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))))+((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5) < (((((w+(g+a)+b))+b))+t5)+((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5))) : False := by
  omega


theorem d191 (a b g t5 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))))+((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5) < (((((w+(g+a)+b))+b))+t5)))
  (h3 : ((g+a) < w))
  (h4 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5 < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b))))))
  (h5 : ((((((a+b))))) ≤ t5)) : False := by
  omega


theorem d193 (a b g t5 w : Nat)
  (h0 : ((((((a+b))))) ≤ t5))
  (h1 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5 < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b))))))
  (h2 : ((g+a) < w))
  (h3 : (w < b))
  (h4 : (0 < a))
  (h5 : (((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))))+((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5) < (((((w+(g+a)+b))+b))+t5))) : False := by
  omega


theorem d195 (a b g t5 w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : (((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5) < (((((w+(g+a)+b))+b))+t5))) : False := by
  omega


theorem d197 (a b g t5 w : Nat)
  (h0 : (((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5) < (((((w+(g+a)+b))+b))+t5)))
  (h1 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d199 (a b g w : Nat)
  (h0 : ((((((a+b)))))+(((((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b))))
  (h1 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d201 (a b g w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : ((((((a+b)))))+(((((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d203 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : ((g+a) < w))
  (h3 : ((((((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d205 (a b g w : Nat)
  (h0 : ((((((a+b))+(b+(a+b)+b))))+(((((a+b))))) < ((((w+(g+a)+b))+b))))
  (h1 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d208 (a b g w : Nat)
  (h0 : (((((w+(g+a)+b))+b)) < (((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))))
  (h1 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h2 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b)) ∨ (((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b)))+((((a+b))))))) : False := by
  omega


theorem d210 (a b g w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b)) ∨ (((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b)))+((((a+b)))))))
  (h2 : (((((w+(g+a)+b))+b)) < (((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))))) : False := by
  omega


theorem d212 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b))))
  (h2 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < 2*((((w+(g+a)+b))+b))))
  (h3 : (w < b))
  (h4 : ((g+a) < w)) : False := by
  omega


theorem d214 (a b g w : Nat)
  (h0 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b)) ∨ (((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b)))+((((a+b)))))))
  (h1 : (((((w+(g+a)+b))+b)) < (((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))))
  (h2 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d216 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b))))
  (h2 : (0 < a))
  (h3 : ((g+a) < w))
  (h4 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < 2*((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d218 (a b g w : Nat)
  (h0 : (((((w+(g+a)+b))+b)) < (((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))))
  (h1 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b)) ∨ (((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b)))+((((a+b)))))))
  (h2 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d220 (a b g w : Nat)
  (h0 : ((g+a) < w))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < 2*((((w+(g+a)+b))+b))))
  (h4 : ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d222 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : ((g+a) < w))
  (h2 : (0 < a))
  (h3 : ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b))))
  (h4 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) < 2*((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d224 (a b g w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d226 (a b g w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))) < ((((w+(g+a)+b))+b)))) : False := by
  omega


theorem d228 (a b g w : Nat)
  (h0 : (((((a+b))))+((((a+b))+(b+(a+b)+b))) < (((w+(g+a)+b))+b)))
  (h1 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d230 (a b d g t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (3*(((w+(g+a)+b))+b)+t4+2*(((d+b))) < 2*(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))) ∨ 3*((((w+(g+a)+b))+b)+t4) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*((((w+(g+a)+b))+b)+t4)+2*(((d+b))) < 2*(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+((((a+b))+(b+(a+b)+b))))))
  (h3 : (b < w+g))
  (h4 : (((((a+b)))+(((a+b))+(b+(a+b)+b))) ≤ t4))
  (h5 : ((g+a) < w)) : False := by
  omega


theorem d232 (a b g w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : (((((a+b))))+((((a+b))+(b+(a+b)+b))) < (((w+(g+a)+b))+b))) : False := by
  omega


theorem d235 (a b g t4 w : Nat)
  (h0 : (w < b))
  (h1 : (((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4 < (((w+(g+a)+b))+b)+((((a+b))+(b+(a+b)+b)))))
  (h2 : ((g+a) < w))
  (h3 : (0 < a))
  (h4 : (((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4)) < 2*(((((w+(g+a)+b))+b)+t4)))) : False := by
  omega


theorem d237 (a b g t4 w : Nat)
  (h0 : (((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4 < (((w+(g+a)+b))+b)+((((a+b))+(b+(a+b)+b)))))
  (h1 : ((g+a) < w))
  (h2 : (((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4)) < 2*(((((w+(g+a)+b))+b)+t4))))
  (h3 : (0 < a))
  (h4 : (w < b)) : False := by
  omega


theorem d239 (a b g t4 w : Nat)
  (h0 : (0 < a))
  (h1 : ((g+a) < w))
  (h2 : (b < w+g))
  (h3 : (w < b))
  (h4 : ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4) < ((((w+(g+a)+b))+b)+t4))) : False := by
  omega


theorem d241 (a b d g t4 t5 w : Nat)
  (h0 : (((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4 < (((w+(g+a)+b))+b)+((((a+b))+(b+(a+b)+b)))))
  (h1 : (w < b))
  (h2 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4) ≤ t5))
  (h3 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h4 : (3*((((w+(g+a)+b))+b)+t4)+t5+2*((((d+b)))+t4) < 2*((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4)) ∨ 3*(((((w+(g+a)+b))+b)+t4)+t5) < 2*(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4) ∨ 3*(((((w+(g+a)+b))+b)+t4)+t5)+2*((((d+b)))+t4) < 2*((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4)+(((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4))))
  (h5 : ((g+a) < w))
  (h6 : (0 < a))
  (h7 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4) < ((((w+(g+a)+b))+b)+t4) ∨ (((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4) < ((((w+(g+a)+b))+b)+t4)+(((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4))) : False := by
  omega


theorem d243 (a b g t4 w : Nat)
  (h0 : ((g+a) < w))
  (h1 : (w < b))
  (h2 : ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4) < ((((w+(g+a)+b))+b)+t4)))
  (h3 : (b < w+g))
  (h4 : (0 < a)) : False := by
  omega


theorem d245 (a b g t4 w : Nat)
  (h0 : ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4) < ((((w+(g+a)+b))+b)+t4)))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (b < w+g))
  (h4 : ((g+a) < w)) : False := by
  omega


theorem d247 (a b g t4 w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4) < ((((w+(g+a)+b))+b)+t4))) : False := by
  omega


theorem d249 (a b g t4 w : Nat)
  (h0 : ((((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4) < ((((w+(g+a)+b))+b)+t4)))
  (h1 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d251 (a b g w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : (((((a+b))))+((((a+b))+(b+(a+b)+b))) < (((w+(g+a)+b))+b))) : False := by
  omega


theorem d253 (a b g w : Nat)
  (h0 : (((((a+b))))+((((a+b))+(b+(a+b)+b))) < (((w+(g+a)+b))+b)))
  (h1 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b))))) : False := by
  omega


theorem d255 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : (((((a+b))+(b+(a+b)+b))) < (((w+(g+a)+b))+b)))
  (h2 : ((g+a) < w))
  (h3 : (w < b)) : False := by
  omega


theorem d257 (a b g w : Nat)
  (h0 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h1 : (((((a+b))+(b+(a+b)+b)))+((((a+b)))) < (((w+(g+a)+b))+b))) : False := by
  omega


theorem d259 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : ((((a+b))+(b+(a+b)+b)) < ((w+(g+a)+b))+b))
  (h2 : (w < b))
  (h3 : ((g+a) < w)) : False := by
  omega


theorem d261 (a b g w : Nat)
  (h0 : ((g+a) < w))
  (h1 : (0 < a))
  (h2 : ((((a+b))+(b+(a+b)+b)) < ((w+(g+a)+b))+b))
  (h3 : (w < b)) : False := by
  omega


theorem d263 (a b d g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (3*(w+(g+a)+b)+t2+2*(d+b) < 2*(((a+b))+(b+(a+b)+b)) ∨ 3*((w+(g+a)+b)+t2) < 2*(b+(a+b)+b) ∨ 3*((w+(g+a)+b)+t2)+2*(d+b) < 2*(((a+b))+(b+(a+b)+b)+b)))
  (h3 : (b < w+g))
  (h4 : ((b+(a+b)+b) ≤ t2))
  (h5 : ((g+a) < w)) : False := by
  omega


theorem d265 (a b g t2 w : Nat)
  (h0 : ((g+a) < w))
  (h1 : (((a+b)) ≤ t2))
  (h2 : ((b+(a+b)+b)+t2 < (w+(g+a)+b)+b))
  (h3 : (0 < a))
  (h4 : (w < b)) : False := by
  omega


theorem d267 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((g+a) < w))
  (h3 : (3*(w+(g+a)+b)+((a+b))+b+2*(d+b) < 2*(((a+b))+(b+(a+b)+b)) ∨ 3*((w+(g+a)+b)+((a+b)))+b < 2*(b+(a+b)+b)))
  (h4 : (b < w+g)) : False := by
  omega


theorem d269 (a b d g w : Nat)
  (h0 : (3*(w+(g+a)+b)+((a+b))+b+2*(d+b) < 2*(((a+b))+(b+(a+b)+b)) ∨ 3*((w+(g+a)+b)+((a+b)))+b < 2*(b+(a+b)+b)))
  (h1 : (w < b))
  (h2 : ((g+a) < w))
  (h3 : (b < w+g))
  (h4 : (0 < a)) : False := by
  omega


theorem d271 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : (b < w+g))
  (h2 : ((g+a)+b < w))
  (h3 : (w < b)) : False := by
  omega


theorem d274 (a b w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : ((b+(a+b)) < 2*w)) : False := by
  omega


theorem d276 (a b w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((b+(a+b)) < 2*w)) : False := by
  omega


theorem d278 (a b g t1 w : Nat)
  (h0 : ((a+b) ≤ t1))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (b+t1 < w+g))
  (h4 : (a+g < w)) : False := by
  omega


theorem d281 (a b g t1 w : Nat)
  (h0 : ((b+(a+b)+t1) < (w+t1)+g))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (0 < a)) : False := by
  omega


theorem d283 (a b g t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : ((b+(a+b)+t1) < (w+t1)+g)) : False := by
  omega


theorem d286 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (a+g < w))
  (h3 : (((b+(a+b)+t1)) < ((w+t1))+g)) : False := by
  omega


theorem d288 (a b g t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (((b+(a+b)+t1)) < ((w+t1))+g)) : False := by
  omega


theorem d290 (a b g t1 w : Nat)
  (h0 : (((b+(a+b)+t1)) < ((w+t1))+g))
  (h1 : (a+g < w))
  (h2 : (w < b))
  (h3 : (0 < a)) : False := by
  omega


theorem d292 (a b g t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (((b+(a+b)+t1)) < ((w+t1))+g)) : False := by
  omega


theorem d294 (a b g t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : (((b+(a+b)+t1)) < ((w+t1))+g))
  (h2 : (w < b))
  (h3 : (0 < a)) : False := by
  omega


theorem d296 (a b g t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (((b+(a+b)+t1)) < ((w+t1))+g)) : False := by
  omega


theorem d298 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (a+g < w))
  (h2 : (0 < a))
  (h3 : ((b+(a+b)+t1) < (w+t1)+g)) : False := by
  omega


theorem d300 (a b d g t1 t2 w : Nat)
  (h0 : (b ≤ t1))
  (h1 : ((b+(a+b)+t1) ≤ t2))
  (h2 : (a+g < w))
  (h3 : (w < b))
  (h4 : (0 < a))
  (h5 : (b < w+g))
  (h6 : (3*(w+t1)+t2+2*(d+t1) < 2*(((a+b))+(b+(a+b)+t1)) ∨ 3*((w+t1)+t2) < 2*(b+(a+b)+t1) ∨ 3*((w+t1)+t2)+2*(d+t1) < 2*(((a+b))+(b+(a+b)+t1)+g))) : False := by
  omega


theorem d303 (a b d g t1 w : Nat)
  (h0 : (3*(w+t1)+g+2*(d+t1) < 2*(((a+b))+(b+(a+b)+t1)) ∨ 3*(w+t1)+g < 2*(b+(a+b)+t1)))
  (h1 : (a+g < w))
  (h2 : (((((a+b)))+(((a+b))+(b+(a+b)+t1))) < 2*(((w+t1)+g))))
  (h3 : (b ≤ t1))
  (h4 : (0 < a)) : False := by
  omega


theorem d305 (a b d g t1 w : Nat)
  (h0 : (3*(w+t1)+g+2*(d+t1) < 2*(((a+b))+(b+(a+b)+t1)) ∨ 3*(w+t1)+g < 2*(b+(a+b)+t1)))
  (h1 : (a+g < w))
  (h2 : (b ≤ t1))
  (h3 : (0 < a))
  (h4 : (((((a+b)))+(((a+b))+(b+(a+b)+t1))) < 2*(((w+t1)+g)))) : False := by
  omega


theorem d307 (a b g t1 w : Nat)
  (h0 : ((((a+b)))+((b+(a+b)+t1)) < ((w+t1)+g)))
  (h1 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1)))) : False := by
  omega


theorem d309 (a b d g t1 t3 w : Nat)
  (h0 : (w < b))
  (h1 : (a+g < w))
  (h2 : (b < w+g))
  (h3 : (0 < a))
  (h4 : (3*((w+t1)+g)+t3+2*((d+t1)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))) ∨ 3*(((w+t1)+g)+t3) < 2*(((a+b))+(b+(a+b)+t1)) ∨ 3*(((w+t1)+g)+t3)+2*((d+t1)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))+((b+(a+b)+t1)))))
  (h5 : ((((a+b))+(b+(a+b)+t1)) < 2*((w+t1)+g)))
  (h6 : ((((a+b))+(b+(a+b)+t1)) ≤ t3))
  (h7 : (((b+(a+b)+t1)) < ((w+t1)+g) ∨ (((a+b)))+(((a+b))+(b+(a+b)+t1)) < ((w+t1)+g)+((b+(a+b)+t1)))) : False := by
  omega


theorem d311 (a b g t1 w : Nat)
  (h0 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1))))
  (h1 : ((((a+b)))+((b+(a+b)+t1)) < ((w+t1)+g))) : False := by
  omega


theorem d314 (a b d g t1 t3 w : Nat)
  (h0 : ((((a+b))+(b+(a+b)+t1))+t3 < ((w+t1)+g)+((b+(a+b)+t1))))
  (h1 : (a+g < w))
  (h2 : (w < b))
  (h3 : (3*((w+t1)+g)+t3+2*((d+t1)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))) ∨ 3*(((w+t1)+g)+t3) < 2*(((a+b))+(b+(a+b)+t1)) ∨ 3*(((w+t1)+g)+t3)+2*((d+t1)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))+((b+(a+b)+t1)))))
  (h4 : (0 < a))
  (h5 : (b < w+g))
  (h6 : ((((((a+b))+(b+(a+b)+t1)))+((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3)) < 2*((((w+t1)+g)+t3)))) : False := by
  omega


theorem d316 (a b d g t1 t3 w : Nat)
  (h0 : (a+g < w))
  (h1 : ((((((a+b))+(b+(a+b)+t1)))+((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3)) < 2*((((w+t1)+g)+t3))))
  (h2 : (w < b))
  (h3 : (3*((w+t1)+g)+t3+2*((d+t1)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))) ∨ 3*(((w+t1)+g)+t3) < 2*(((a+b))+(b+(a+b)+t1)) ∨ 3*(((w+t1)+g)+t3)+2*((d+t1)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))+((b+(a+b)+t1)))))
  (h4 : ((((a+b))+(b+(a+b)+t1))+t3 < ((w+t1)+g)+((b+(a+b)+t1))))
  (h5 : (0 < a))
  (h6 : (b < w+g)) : False := by
  omega


theorem d318 (a b g t1 t3 w : Nat)
  (h0 : (a+g < w))
  (h1 : (0 < a))
  (h2 : ((((a+b))+(b+(a+b)+t1))+t3 < ((w+t1)+g)+((b+(a+b)+t1))))
  (h3 : (((((a+b))+(b+(a+b)+t1)))+(((b+(a+b)+t1))+(((a+b)))+t3) < (((w+t1)+g)+t3)))
  (h4 : (b < w+g))
  (h5 : ((((a+b))) ≤ t3))
  (h6 : (w < b)) : False := by
  omega


theorem d320 (a b d g t1 t3 t4 w : Nat)
  (h0 : (a+g < w))
  (h1 : (3*(((w+t1)+g)+t3)+t4+2*(((d+t1))+t3) < 2*(((((a+b))+(b+(a+b)+t1)))+((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3)) ∨ 3*((((w+t1)+g)+t3)+t4) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3) ∨ 3*((((w+t1)+g)+t3)+t4)+2*(((d+t1))+t3) < 2*(((((a+b))+(b+(a+b)+t1)))+((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3)+(((b+(a+b)+t1))+(((a+b)))+t3))))
  (h2 : ((((a+b))+(b+(a+b)+t1))+t3 < ((w+t1)+g)+((b+(a+b)+t1))))
  (h3 : (((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3) ≤ t4))
  (h4 : (0 < a))
  (h5 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1))))
  (h6 : (b < w+g))
  (h7 : (w < b))
  (h8 : ((((b+(a+b)+t1))+(((a+b)))+t3) < (((w+t1)+g)+t3) ∨ ((((a+b))+(b+(a+b)+t1)))+((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3) < (((w+t1)+g)+t3)+(((b+(a+b)+t1))+(((a+b)))+t3))) : False := by
  omega


theorem d322 (a b g t1 t3 w : Nat)
  (h0 : (a+g < w))
  (h1 : (b < w+g))
  (h2 : (((((a+b))+(b+(a+b)+t1)))+(((b+(a+b)+t1))+(((a+b)))+t3) < (((w+t1)+g)+t3)))
  (h3 : (w < b))
  (h4 : ((((a+b))) ≤ t3))
  (h5 : (0 < a))
  (h6 : ((((a+b))+(b+(a+b)+t1))+t3 < ((w+t1)+g)+((b+(a+b)+t1)))) : False := by
  omega


theorem d324 (a b g t1 t3 w : Nat)
  (h0 : (((((a+b))+(b+(a+b)+t1)))+(((b+(a+b)+t1))+(((a+b)))+t3) < (((w+t1)+g)+t3)))
  (h1 : (b < w+g))
  (h2 : ((((a+b))) ≤ t3))
  (h3 : (a+g < w))
  (h4 : (w < b))
  (h5 : (0 < a))
  (h6 : ((((a+b))+(b+(a+b)+t1))+t3 < ((w+t1)+g)+((b+(a+b)+t1)))) : False := by
  omega


theorem d326 (a b g t1 t3 w : Nat)
  (h0 : ((((b+(a+b)+t1))+(((a+b)))+t3) < (((w+t1)+g)+t3)))
  (h1 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1)))) : False := by
  omega


end Five.Cuts.Elems
