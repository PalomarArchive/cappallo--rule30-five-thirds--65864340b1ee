module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d965 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (a ≤ t0))
  (h2 : (0 < a))
  (h3 : (b+t0 < w+g))
  (h4 : (b+(g+a+t0) < (w+t0))) : False := by
  omega


theorem d967 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (a ≤ t0))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : (b+(g+a+t0) < (w+t0))) : False := by
  omega


theorem d971 (a b g t0 w : Nat)
  (h0 : ((g+a+t0) < (w+t0)))
  (h1 : ((((a+b+t0))+(b+(a+b+t0)+b)) < (((w+t0)+(g+a+t0)+b))+b))
  (h2 : (0 < a))
  (h3 : (w < b)) : False := by
  omega


theorem d973 (a b g t0 w : Nat)
  (h0 : ((((a+b+t0))+(b+(a+b+t0)+b)) < (((w+t0)+(g+a+t0)+b))+b))
  (h1 : (w < b))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (0 < a)) : False := by
  omega


theorem d975 (a b d g t0 w : Nat)
  (h0 : (0 < b))
  (h1 : (w < b))
  (h2 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) < 2*((((w+t0)+(g+a+t0)+b)))))
  (h3 : ((g+a+t0) < (w+t0)))
  (h4 : (3*(w+t0)+b+(g+a+t0)+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+b)+(g+a+t0) < 2*(a+b+t0)))
  (h5 : (0 < a))
  (h6 : (a ≤ t0)) : False := by
  omega


theorem d977 (a b g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : ((g+a+t0) < (w+t0)))
  (h2 : ((((a+b+t0))+(b+(a+b+t0)+b)) < (((w+t0)+(g+a+t0)+b))+b))
  (h3 : (w < b)) : False := by
  omega


theorem d979 (a b d g t0 t3 w : Nat)
  (h0 : (3*(((w+t0)+(g+a+t0)+b))+t3+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*((((w+t0)+(g+a+t0)+b))+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+b)) ∨ 3*((((w+t0)+(g+a+t0)+b))+t3)+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+b)))
  (h1 : (a ≤ t0))
  (h2 : (0 < a))
  (h3 : (b+t0 < w+g))
  (h4 : ((((a+b+t0))+(b+(a+b+t0)+b)) ≤ t3))
  (h5 : (w < b))
  (h6 : ((g+a+t0) < (w+t0))) : False := by
  omega


theorem d981 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : ((((a+b+t0))+(b+(a+b+t0)+b)) < (((w+t0)+(g+a+t0)+b))+b))
  (h3 : ((g+a+t0) < (w+t0))) : False := by
  omega


theorem d984 (a b d g t0 t3 w : Nat)
  (h0 : (w < b))
  (h1 : (3*(((w+t0)+(g+a+t0)+b))+t3+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*((((w+t0)+(g+a+t0)+b))+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+b)) ∨ 3*((((w+t0)+(g+a+t0)+b))+t3)+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+b)))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (0 < a))
  (h4 : (a ≤ t0))
  (h5 : (b+t0 < w+g))
  (h6 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)) < 2*(((((w+t0)+(g+a+t0)+b))+t3)))) : False := by
  omega


theorem d986 (a b d g t0 t3 w : Nat)
  (h0 : (3*(((w+t0)+(g+a+t0)+b))+t3+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*((((w+t0)+(g+a+t0)+b))+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+b)) ∨ 3*((((w+t0)+(g+a+t0)+b))+t3)+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+b)))
  (h1 : ((g+a+t0) < (w+t0)))
  (h2 : (w < b))
  (h3 : (a ≤ t0))
  (h4 : (0 < a))
  (h5 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)) < 2*(((((w+t0)+(g+a+t0)+b))+t3))))
  (h6 : (b+t0 < w+g)) : False := by
  omega


theorem d988 (a b g t0 t3 t4 w : Nat)
  (h0 : ((g+a+t0) < (w+t0)))
  (h1 : (b+t0 < w+g))
  (h2 : (0 < a))
  (h3 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3) ≤ t4))
  (h4 : (w < b))
  (h5 : (a ≤ t0))
  (h6 : (((((a+b+t0))+(b+(a+b+t0)+b)))+t4 < ((((w+t0)+(g+a+t0)+b))+t3)+b)) : False := by
  omega


theorem d990 (a b d g t0 t3 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (3*((((w+t0)+(g+a+t0)+b))+t3)+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)+b+2*((((d+t0)+b))+t3) < 2*(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)) ∨ 3*(((((w+t0)+(g+a+t0)+b))+t3)+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3))+b < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)))
  (h2 : (0 < a))
  (h3 : ((((a+b+t0))) ≤ t3))
  (h4 : (b+t0 < w+g)) : False := by
  omega


theorem d992 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (3*((((w+t0)+(g+a+t0)+b))+t3)+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)+b+2*((((d+t0)+b))+t3) < 2*(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)) ∨ 3*(((((w+t0)+(g+a+t0)+b))+t3)+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3))+b < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)))
  (h3 : (b+t0 < w+g))
  (h4 : ((((a+b+t0))) ≤ t3)) : False := by
  omega


theorem d996 (a b d g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (3*(((w+t0)+(g+a+t0)+b))+b+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*(((w+t0)+(g+a+t0)+b))+b < 2*(((a+b+t0))+(b+(a+b+t0)+b))))
  (h4 : (((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) < 2*((((((w+t0)+(g+a+t0)+b))+b)))))
  (h5 : (a ≤ t0)) : False := by
  omega


theorem d998 (a b d g t0 w : Nat)
  (h0 : (3*(((w+t0)+(g+a+t0)+b))+b+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*(((w+t0)+(g+a+t0)+b))+b < 2*(((a+b+t0))+(b+(a+b+t0)+b))))
  (h1 : (0 < a))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (w < b))
  (h4 : (a ≤ t0))
  (h5 : (((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) < 2*((((((w+t0)+(g+a+t0)+b))+b))))) : False := by
  omega


theorem d1000 (a b g t0 w : Nat)
  (h0 : ((((((a+b+t0)))))+(((((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b))))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1002 (a b d g t0 t5 w : Nat)
  (h0 : (3*(((((w+t0)+(g+a+t0)+b))+b))+t5+2*(((((d+t0)+b)))) < 2*((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) ∨ 3*((((((w+t0)+(g+a+t0)+b))+b))+t5) < 2*(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))) ∨ 3*((((((w+t0)+(g+a+t0)+b))+b))+t5)+2*(((((d+t0)+b)))) < 2*((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))+(b+(a+b+t0)+b)))))))
  (h1 : ((g+a+t0) < (w+t0)))
  (h2 : (0 < a))
  (h3 : (b+t0 < w+g))
  (h4 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))) ≤ t5))
  (h5 : (a ≤ t0))
  (h6 : (w < b)) : False := by
  omega


theorem d1004 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : ((((((a+b+t0)))))+(((((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b)))) : False := by
  omega


theorem d1007 (a b g t0 t5 w : Nat)
  (h0 : ((g+a+t0) < (w+t0)))
  (h1 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5 < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b))))))
  (h2 : (w < b))
  (h3 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h4 : ((((((a+b+t0))))) ≤ t5))
  (h5 : (0 < a))
  (h6 : (a ≤ t0))
  (h7 : (((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5) ∨ ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))+((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5)+((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5))) : False := by
  omega


theorem d1009 (a b g t0 t5 w : Nat)
  (h0 : (((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5) ∨ ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))+((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5)+((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5)))
  (h1 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5 < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b))))))
  (h2 : ((((((a+b+t0))))) ≤ t5))
  (h3 : (0 < a))
  (h4 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h5 : (w < b))
  (h6 : ((g+a+t0) < (w+t0)))
  (h7 : (a ≤ t0)) : False := by
  omega


theorem d1011 (a b g t0 t5 w : Nat)
  (h0 : (((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))+((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5)))
  (h1 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5 < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b))))))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (w < b))
  (h4 : (0 < a))
  (h5 : ((((((a+b+t0))))) ≤ t5))
  (h6 : (a ≤ t0)) : False := by
  omega


theorem d1013 (a b g t0 t5 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5 < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b))))))
  (h2 : (w < b))
  (h3 : (a ≤ t0))
  (h4 : ((((((a+b+t0))))) ≤ t5))
  (h5 : (0 < a))
  (h6 : ((g+a+t0) < (w+t0)))
  (h7 : (((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5) ∨ ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))+((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5)+((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5))) : False := by
  omega


theorem d1015 (a b g t0 t5 w : Nat)
  (h0 : ((((((a+b+t0))))) ≤ t5))
  (h1 : (0 < a))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (w < b))
  (h4 : (((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))+((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5)))
  (h5 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5 < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b))))))
  (h6 : (a ≤ t0)) : False := by
  omega


theorem d1017 (a b g t0 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : ((g+a+t0) < (w+t0)))
  (h4 : ((((((a+b+t0))))) ≤ t5))
  (h5 : (((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))+((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5)))
  (h6 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5 < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b)))))) : False := by
  omega


theorem d1019 (a b g t0 t5 w : Nat)
  (h0 : (((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5)))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1021 (a b g t0 t5 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : (((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5) < ((((((w+t0)+(g+a+t0)+b))+b))+t5))) : False := by
  omega


theorem d1023 (a b g t0 w : Nat)
  (h0 : ((((((a+b+t0)))))+(((((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b))))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1025 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : ((((((a+b+t0)))))+(((((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b)))) : False := by
  omega


theorem d1027 (a b g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : ((((((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b)))) : False := by
  omega


theorem d1029 (a b g t0 w : Nat)
  (h0 : ((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b))))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1032 (a b g t0 w : Nat)
  (h0 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b)) ∨ (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))))))
  (h1 : ((((((w+t0)+(g+a+t0)+b))+b)) < (((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))))
  (h2 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1034 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b)) ∨ (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))))))
  (h2 : ((((((w+t0)+(g+a+t0)+b))+b)) < (((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))) : False := by
  omega


theorem d1036 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (0 < a))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (w < b))
  (h4 : (a ≤ t0))
  (h5 : ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b)))) : False := by
  omega


theorem d1038 (a b g t0 w : Nat)
  (h0 : ((((((w+t0)+(g+a+t0)+b))+b)) < (((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h2 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b)) ∨ (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))))) : False := by
  omega


theorem d1040 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : ((g+a+t0) < (w+t0)))
  (h2 : (b+t0 < w+g))
  (h3 : (0 < a))
  (h4 : (a ≤ t0))
  (h5 : ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b)))) : False := by
  omega


theorem d1042 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : ((((((w+t0)+(g+a+t0)+b))+b)) < (((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))))
  (h2 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b)) ∨ (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))) < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))))) : False := by
  omega


theorem d1044 (a b g t0 w : Nat)
  (h0 : ((g+a+t0) < (w+t0)))
  (h1 : (b+t0 < w+g))
  (h2 : (w < b))
  (h3 : ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b))))
  (h4 : (0 < a))
  (h5 : (a ≤ t0)) : False := by
  omega


theorem d1046 (a b g t0 w : Nat)
  (h0 : ((g+a+t0) < (w+t0)))
  (h1 : (a ≤ t0))
  (h2 : (w < b))
  (h3 : ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b))))
  (h4 : (b+t0 < w+g))
  (h5 : (0 < a)) : False := by
  omega


theorem d1048 (a b g t0 w : Nat)
  (h0 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b))))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1050 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))) < (((((w+t0)+(g+a+t0)+b))+b)))) : False := by
  omega


theorem d1052 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : (((((a+b+t0))))+((((a+b+t0))+(b+(a+b+t0)+b))) < ((((w+t0)+(g+a+t0)+b))+b))) : False := by
  omega


theorem d1054 (a b d g t0 t4 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (b+t0 < w+g))
  (h2 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ≤ t4))
  (h3 : (w < b))
  (h4 : (3*((((w+t0)+(g+a+t0)+b))+b)+t4+2*((((d+t0)+b))) < 2*(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))) ∨ 3*(((((w+t0)+(g+a+t0)+b))+b)+t4) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*(((((w+t0)+(g+a+t0)+b))+b)+t4)+2*((((d+t0)+b))) < 2*(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))+(b+(a+b+t0)+b))))))
  (h5 : ((g+a+t0) < (w+t0)))
  (h6 : (0 < a)) : False := by
  omega


theorem d1056 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : (((((a+b+t0))))+((((a+b+t0))+(b+(a+b+t0)+b))) < ((((w+t0)+(g+a+t0)+b))+b))) : False := by
  omega


theorem d1059 (a b g t0 t4 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (a ≤ t0))
  (h3 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4 < ((((w+t0)+(g+a+t0)+b))+b)+((((a+b+t0))+(b+(a+b+t0)+b)))))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4)) < 2*((((((w+t0)+(g+a+t0)+b))+b)+t4)))) : False := by
  omega


theorem d1061 (a b g t0 t4 w : Nat)
  (h0 : (((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4)) < 2*((((((w+t0)+(g+a+t0)+b))+b)+t4))))
  (h1 : (a ≤ t0))
  (h2 : (0 < a))
  (h3 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4 < ((((w+t0)+(g+a+t0)+b))+b)+((((a+b+t0))+(b+(a+b+t0)+b)))))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (w < b)) : False := by
  omega


theorem d1063 (a b g t0 t4 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : (b+t0 < w+g))
  (h4 : ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4) < (((((w+t0)+(g+a+t0)+b))+b)+t4)))
  (h5 : ((g+a+t0) < (w+t0))) : False := by
  omega


theorem d1065 (a b d g t0 t4 t5 w : Nat)
  (h0 : (w < b))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h2 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4) ≤ t5))
  (h3 : (a ≤ t0))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (0 < a))
  (h6 : (3*(((((w+t0)+(g+a+t0)+b))+b)+t4)+t5+2*(((((d+t0)+b)))+t4) < 2*((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4)) ∨ 3*((((((w+t0)+(g+a+t0)+b))+b)+t4)+t5) < 2*(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4) ∨ 3*((((((w+t0)+(g+a+t0)+b))+b)+t4)+t5)+2*(((((d+t0)+b)))+t4) < 2*((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4)+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4))))
  (h7 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4 < ((((w+t0)+(g+a+t0)+b))+b)+((((a+b+t0))+(b+(a+b+t0)+b)))))
  (h8 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4) < (((((w+t0)+(g+a+t0)+b))+b)+t4) ∨ (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4) < (((((w+t0)+(g+a+t0)+b))+b)+t4)+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4))) : False := by
  omega


theorem d1067 (a b g t0 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b+t0 < w+g))
  (h3 : (a ≤ t0))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4) < (((((w+t0)+(g+a+t0)+b))+b)+t4))) : False := by
  omega


theorem d1069 (a b g t0 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (b+t0 < w+g))
  (h2 : (a ≤ t0))
  (h3 : ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4) < (((((w+t0)+(g+a+t0)+b))+b)+t4)))
  (h4 : (w < b))
  (h5 : ((g+a+t0) < (w+t0))) : False := by
  omega


theorem d1071 (a b g t0 t4 w : Nat)
  (h0 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4) < (((((w+t0)+(g+a+t0)+b))+b)+t4)))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1073 (a b g t0 t4 w : Nat)
  (h0 : ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4) < (((((w+t0)+(g+a+t0)+b))+b)+t4)))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1075 (a b g t0 w : Nat)
  (h0 : (((((a+b+t0))))+((((a+b+t0))+(b+(a+b+t0)+b))) < ((((w+t0)+(g+a+t0)+b))+b)))
  (h1 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))) : False := by
  omega


theorem d1077 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : (((((a+b+t0))))+((((a+b+t0))+(b+(a+b+t0)+b))) < ((((w+t0)+(g+a+t0)+b))+b))) : False := by
  omega


theorem d1079 (a b g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (((((a+b+t0))+(b+(a+b+t0)+b))) < ((((w+t0)+(g+a+t0)+b))+b))) : False := by
  omega


theorem d1081 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h1 : (((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))) < ((((w+t0)+(g+a+t0)+b))+b))) : False := by
  omega


theorem d1083 (a b g t0 w : Nat)
  (h0 : ((g+a+t0) < (w+t0)))
  (h1 : (0 < a))
  (h2 : ((((a+b+t0))+(b+(a+b+t0)+b)) < (((w+t0)+(g+a+t0)+b))+b))
  (h3 : (w < b)) : False := by
  omega


theorem d1085 (a b g t0 w : Nat)
  (h0 : ((g+a+t0) < (w+t0)))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : ((((a+b+t0))+(b+(a+b+t0)+b)) < (((w+t0)+(g+a+t0)+b))+b)) : False := by
  omega


theorem d1087 (a b d g t0 t2 w : Nat)
  (h0 : ((b+(a+b+t0)+b) ≤ t2))
  (h1 : (3*((w+t0)+(g+a+t0)+b)+t2+2*((d+t0)+b) < 2*(((a+b+t0))+(b+(a+b+t0)+b)) ∨ 3*(((w+t0)+(g+a+t0)+b)+t2) < 2*(b+(a+b+t0)+b) ∨ 3*(((w+t0)+(g+a+t0)+b)+t2)+2*((d+t0)+b) < 2*(((a+b+t0))+(b+(a+b+t0)+b)+b)))
  (h2 : ((g+a+t0) < (w+t0)))
  (h3 : (b+t0 < w+g))
  (h4 : (w < b))
  (h5 : (a ≤ t0))
  (h6 : (0 < a)) : False := by
  omega


theorem d1089 (a b g t0 t2 w : Nat)
  (h0 : ((g+a+t0) < (w+t0)))
  (h1 : (w < b))
  (h2 : (((a+b+t0)) ≤ t2))
  (h3 : ((b+(a+b+t0)+b)+t2 < ((w+t0)+(g+a+t0)+b)+b))
  (h4 : (0 < a)) : False := by
  omega


theorem d1091 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : ((g+a+t0) < (w+t0)))
  (h2 : (b+t0 < w+g))
  (h3 : (w < b))
  (h4 : (a ≤ t0))
  (h5 : (3*((w+t0)+(g+a+t0)+b)+((a+b+t0))+b+2*((d+t0)+b) < 2*(((a+b+t0))+(b+(a+b+t0)+b)) ∨ 3*(((w+t0)+(g+a+t0)+b)+((a+b+t0)))+b < 2*(b+(a+b+t0)+b))) : False := by
  omega


theorem d1093 (a b d g t0 w : Nat)
  (h0 : (3*((w+t0)+(g+a+t0)+b)+((a+b+t0))+b+2*((d+t0)+b) < 2*(((a+b+t0))+(b+(a+b+t0)+b)) ∨ 3*(((w+t0)+(g+a+t0)+b)+((a+b+t0)))+b < 2*(b+(a+b+t0)+b)))
  (h1 : (b+t0 < w+g))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : (a ≤ t0))
  (h5 : ((g+a+t0) < (w+t0))) : False := by
  omega


theorem d1095 (a b g t0 w : Nat)
  (h0 : ((g+a+t0)+b < (w+t0)))
  (h1 : (b+t0 < w+g))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : (a ≤ t0)) : False := by
  omega


theorem d1099 (a b d g t0 w : Nat)
  (h0 : (a+g < w))
  (h1 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h2 : (0 < a))
  (h3 : (0 < g))
  (h4 : (w < b))
  (h5 : ((b+(b+(a+b+t0))) < 2*(((w+t0))))) : False := by
  omega


theorem d1101 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (0 < g))
  (h2 : ((b+(b+(a+b+t0))) < 2*(((w+t0)))))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (w < b))
  (h5 : (a+g < w)) : False := by
  omega


theorem d1103 (a b g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a+g < w))
  (h2 : (w < b))
  (h3 : (b+(g+(a+b+t0)) < ((w+t0))))
  (h4 : (0 < g)) : False := by
  omega


theorem d1107 (a b d g t0 t2 w : Nat)
  (h0 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h1 : ((b+(a+b+t0)) ≤ t2))
  (h2 : (0 < g))
  (h3 : (0 < a))
  (h4 : ((b+(b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (a+g < w))
  (h6 : (w < b)) : False := by
  omega


theorem d1109 (a b d g t0 t2 w : Nat)
  (h0 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h1 : (a+g < w))
  (h2 : (0 < a))
  (h3 : (w < b))
  (h4 : (0 < g))
  (h5 : ((b+(b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h6 : ((b+(a+b+t0)) ≤ t2)) : False := by
  omega


theorem d1111 (a b d g t0 t2 w : Nat)
  (h0 : (0 < g))
  (h1 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h2 : (0 < a))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (w < b))
  (h5 : (a+g < w))
  (h6 : ((b+(b+(b+(b+(a+b+t0))+t2))) < 2*(((((w+t0))+t2)))))
  (h7 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h8 : ((b+(a+b+t0)) ≤ t2)) : False := by
  omega


theorem d1113 (a b d g t0 t2 t4 w : Nat)
  (h0 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))))))
  (h1 : (0 < a))
  (h2 : ((b+(b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (w < b))
  (h5 : (0 < g))
  (h6 : ((b+(b+(b+(a+b+t0))+t2)) ≤ t4))
  (h7 : (a+g < w)) : False := by
  omega


theorem d1115 (a b d g t0 t2 t4 w : Nat)
  (h0 : (a+g < w))
  (h1 : ((b+(b+(b+(a+b+t0))+t2)) ≤ t4))
  (h2 : ((b+(a+b+t0)) ≤ t2))
  (h3 : (w < b))
  (h4 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))))))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : (0 < a))
  (h7 : (0 < g)) : False := by
  omega


theorem d1117 (a b d g t0 t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))))))
  (h2 : (0 < g))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (w < b))
  (h5 : (a+g < w))
  (h6 : (b ≤ t4))
  (h7 : ((b+(b+(b+(a+b+t0))+t2))+t4 < ((((w+t0))+t2))+(((g+(a+b+t0)))))) : False := by
  omega


theorem d1120 (a b d g t0 t2 t4 w : Nat)
  (h0 : (a+g < w))
  (h1 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h2 : (0 < a))
  (h3 : (0 < g))
  (h4 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))))))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : (w < b))
  (h7 : ((((b+(b+(b+(a+b+t0))+t2)))+(b+(b+(b+(b+(a+b+t0))+t2))+t4)) < 2*((((((w+t0))+t2))+t4)))) : False := by
  omega


theorem d1122 (a b d g t0 t2 t4 w : Nat)
  (h0 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))))))
  (h4 : ((((b+(b+(b+(a+b+t0))+t2)))+(b+(b+(b+(b+(a+b+t0))+t2))+t4)) < 2*((((((w+t0))+t2))+t4))))
  (h5 : (0 < g))
  (h6 : ((b+(a+b+t0)) ≤ t2))
  (h7 : (a+g < w)) : False := by
  omega


theorem d1124 (a b g t0 t2 t4 t5 w : Nat)
  (h0 : ((b+(b+(b+(b+(a+b+t0))+t2))+t4) ≤ t5))
  (h1 : ((b+(a+b+t0)) ≤ t2))
  (h2 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h3 : (a+g < w))
  (h4 : (0 < g))
  (h5 : (0 < a))
  (h6 : (w < b))
  (h7 : (((b+(b+(b+(a+b+t0))+t2)))+t5 < (((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))) : False := by
  omega


theorem d1126 (a b d g t0 t2 t4 w : Nat)
  (h0 : (3*(((((w+t0))+t2))+t4)+(b+(b+(b+(b+(a+b+t0))+t2))+t4)+((((g+(a+b+t0)))))+2*(((((d+t0))+t2))+t4) < 2*(((b+(b+(b+(a+b+t0))+t2)))+(b+(b+(b+(b+(a+b+t0))+t2))+t4)) ∨ 3*((((((w+t0))+t2))+t4)+(b+(b+(b+(b+(a+b+t0))+t2))+t4))+((((g+(a+b+t0))))) < 2*(b+(b+(b+(b+(a+b+t0))+t2))+t4)))
  (h1 : (0 < a))
  (h2 : ((b+(a+b+t0)) ≤ t2))
  (h3 : (w < b))
  (h4 : (a+g < w))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : (b ≤ t4)) : False := by
  omega


end Five.Cuts.Elems
