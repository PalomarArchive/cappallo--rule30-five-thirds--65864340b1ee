module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d651 (a b d g t5 w : Nat)
  (h0 : (3*((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5+2*((((d+(a+b)))+((b+(a+b)+(a+b))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) ∨ 3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5) < 2*(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))) ∨ 3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)+2*((((d+(a+b)))+((b+(a+b)+(a+b))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))))
  (h1 : (a+g < w))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (0 < a))
  (h5 : ((((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)) < 2*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)))) : False := by
  omega


theorem d653 (a b d g t5 w : Nat)
  (h0 : (w < b))
  (h1 : (3*((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5+2*((((d+(a+b)))+((b+(a+b)+(a+b))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) ∨ 3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5) < 2*(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))) ∨ 3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)+2*((((d+(a+b)))+((b+(a+b)+(a+b))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))))
  (h2 : (b < w+g))
  (h3 : (0 < a))
  (h4 : ((((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)) < 2*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5))))
  (h5 : (a+g < w)) : False := by
  omega


theorem d655 (a b g t5 t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : (w < b))
  (h2 : (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5) ≤ t6))
  (h3 : (a+g < w))
  (h4 : (0 < a))
  (h5 : (((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)+(((((b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d657 (a b d g t5 w : Nat)
  (h0 : (3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)+(((((b+(a+b)+(a+b))))))+2*(((((d+(a+b)))+((b+(a+b)+(a+b)))))+t5) < 2*(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)) ∨ 3*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5))+(((((b+(a+b)+(a+b)))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)))
  (h1 : (0 < a))
  (h2 : ((((b+(b+(a+b)+(a+b))))) ≤ t5))
  (h3 : (w < b))
  (h4 : (b < w+g))
  (h5 : (a+g < w)) : False := by
  omega


theorem d659 (a b d g t5 w : Nat)
  (h0 : (w < b))
  (h1 : (a+g < w))
  (h2 : (3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)+(((((b+(a+b)+(a+b))))))+2*(((((d+(a+b)))+((b+(a+b)+(a+b)))))+t5) < 2*(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)) ∨ 3*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5))+(((((b+(a+b)+(a+b)))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)))
  (h3 : (0 < a))
  (h4 : (b < w+g))
  (h5 : ((((b+(b+(a+b)+(a+b))))) ≤ t5)) : False := by
  omega


theorem d662 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : ((((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))) < 2*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))))))
  (h2 : (0 < a))
  (h3 : (a+g < w)) : False := by
  omega


theorem d664 (a b g w : Nat)
  (h0 : ((((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))) < 2*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))))))
  (h1 : (a+g < w))
  (h2 : (w < b))
  (h3 : (0 < a)) : False := by
  omega


theorem d666 (a b g w : Nat)
  (h0 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h1 : (((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) < (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d668 (a b d g t6 w : Nat)
  (h0 : (w < b))
  (h1 : (a+g < w))
  (h2 : (0 < a))
  (h3 : (b < w+g))
  (h4 : (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) ≤ t6))
  (h5 : (3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6+2*(((((d+(a+b)))+((b+(a+b)+(a+b)))))) < 2*(((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))) ∨ 3*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) ∨ 3*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6)+2*(((((d+(a+b)))+((b+(a+b)+(a+b)))))) < 2*(((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))) : False := by
  omega


theorem d670 (a b g w : Nat)
  (h0 : (((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) < (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))))
  (h1 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d673 (a b g t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h2 : (a+g < w))
  (h3 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h4 : (0 < a))
  (h5 : (w < b))
  (h6 : ((((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6) ∨ (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6)+(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6))) : False := by
  omega


theorem d675 (a b g t6 w : Nat)
  (h0 : (0 < a))
  (h1 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h2 : ((((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6) ∨ (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6)+(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6)))
  (h3 : (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h4 : (w < b))
  (h5 : (a+g < w))
  (h6 : (b < w+g)) : False := by
  omega


theorem d677 (a b g t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6)))
  (h2 : (0 < a))
  (h3 : (a+g < w))
  (h4 : (w < b)) : False := by
  omega


theorem d679 (a b g t6 w : Nat)
  (h0 : (w < b))
  (h1 : (a+g < w))
  (h2 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h3 : (0 < a))
  (h4 : (b < w+g))
  (h5 : (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h6 : ((((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6) ∨ (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6)+(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6))) : False := by
  omega


theorem d681 (a b g t6 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (0 < a))
  (h3 : ((((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6)))
  (h4 : (a+g < w)) : False := by
  omega


theorem d683 (a b g t6 w : Nat)
  (h0 : ((((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6)))
  (h1 : (b < w+g))
  (h2 : (0 < a))
  (h3 : (w < b))
  (h4 : (a+g < w)) : False := by
  omega


theorem d685 (a b g t6 w : Nat)
  (h0 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h1 : ((((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6))) : False := by
  omega


theorem d687 (a b g t6 w : Nat)
  (h0 : ((((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6)))
  (h1 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d689 (a b g w : Nat)
  (h0 : (((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) < (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))))
  (h1 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d691 (a b d g w : Nat)
  (h0 : (3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+2*(((((d+(a+b)))+((b+(a+b)+(a+b)))))) < 2*(((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))) ∨ 3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d693 (a b d g w : Nat)
  (h0 : (3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+2*(((((d+(a+b)))+((b+(a+b)+(a+b)))))) < 2*(((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))) ∨ 3*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d695 (a b d g w : Nat)
  (h0 : (3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+2*(((((d+(a+b)))+((b+(a+b)+(a+b)))))) < 2*(((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))) ∨ 3*((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d697 (a b g w : Nat)
  (h0 : (b < w+g))
  (h1 : ((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))))
  (h2 : (w < b))
  (h3 : (a+g < w))
  (h4 : (0 < a)) : False := by
  omega


theorem d699 (a b g w : Nat)
  (h0 : (b < w+g))
  (h1 : (w < b))
  (h2 : ((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))))
  (h3 : (a+g < w))
  (h4 : (0 < a)) : False := by
  omega


theorem d701 (a b d g t4 w : Nat)
  (h0 : ((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))) ≤ t4))
  (h1 : (0 < a))
  (h2 : (b < w+g))
  (h3 : (3*(((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))+t4+2*(((d+(a+b)))+((b+(a+b)+(a+b)))) < 2*(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))) ∨ 3*((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))+t4) < 2*(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))) ∨ 3*((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))+t4)+2*(((d+(a+b)))+((b+(a+b)+(a+b)))) < 2*(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))))))
  (h4 : (a+g < w))
  (h5 : (w < b)) : False := by
  omega


theorem d703 (a b g t4 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (b < w+g))
  (h3 : (((b+(b+(a+b)+(a+b)))) ≤ t4))
  (h4 : (a+g < w))
  (h5 : ((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))+t4 < (((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))))) : False := by
  omega


theorem d705 (a b d g w : Nat)
  (h0 : (3*(((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))+((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b))))+2*(((d+(a+b)))+((b+(a+b)+(a+b)))) < 2*(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))) ∨ 3*((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))+((b+(b+(a+b)+(a+b)))))+(((b+(a+b)+(a+b)))) < 2*(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) : False := by
  omega


theorem d707 (a b d g w : Nat)
  (h0 : (3*(((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))+((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b))))+2*(((d+(a+b)))+((b+(a+b)+(a+b)))) < 2*(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))) ∨ 3*((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))+((b+(b+(a+b)+(a+b)))))+(((b+(a+b)+(a+b)))) < 2*(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) : False := by
  omega


theorem d709 (a b g w : Nat)
  (h0 : ((((a+b))+b)+((b+(a+b)+(a+b))) < ((w+g+(a+b)))))
  (h1 : ((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))) < (((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) : False := by
  omega


theorem d711 (a b d g t2 w : Nat)
  (h0 : ((b+(a+b)+(a+b)) ≤ t2))
  (h1 : (3*(w+g+(a+b))+t2+2*(d+(a+b)) < 2*(b+(b+(a+b)+(a+b))) ∨ 3*((w+g+(a+b))+t2) < 2*(b+(a+b)+(a+b)) ∨ 3*((w+g+(a+b))+t2)+2*(d+(a+b)) < 2*(b+(b+(a+b)+(a+b))+((a+b)))))
  (h2 : (b < w+g))
  (h3 : (a+g < w))
  (h4 : (w < b))
  (h5 : (0 < a)) : False := by
  omega


theorem d713 (a b g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b ≤ t2))
  (h3 : ((b+(a+b)+(a+b))+t2 < (w+g+(a+b))+((a+b))))
  (h4 : (a+g < w)) : False := by
  omega


theorem d715 (a b d g w : Nat)
  (h0 : (a+g < w))
  (h1 : (0 < a))
  (h2 : (b < w+g))
  (h3 : (3*(w+g+(a+b))+b+((a+b))+2*(d+(a+b)) < 2*(b+(b+(a+b)+(a+b))) ∨ 3*((w+g+(a+b))+b)+((a+b)) < 2*(b+(a+b)+(a+b))))
  (h4 : (w < b)) : False := by
  omega


theorem d717 (a b d g w : Nat)
  (h0 : (b < w+g))
  (h1 : (a+g < w))
  (h2 : (0 < a))
  (h3 : (w < b))
  (h4 : (3*(w+g+(a+b))+b+((a+b))+2*(d+(a+b)) < 2*(b+(b+(a+b)+(a+b))) ∨ 3*((w+g+(a+b))+b)+((a+b)) < 2*(b+(a+b)+(a+b)))) : False := by
  omega


theorem d719 (a b g w : Nat)
  (h0 : (g+(a+b) < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (b < w+g)) : False := by
  omega


theorem d723 (a b g t0 w : Nat)
  (h0 : (g < w+a))
  (h1 : ((b+(b+(a+b+t0))) < 2*(((w+t0)))))
  (h2 : (b+t0 < w+g))
  (h3 : (w < b)) : False := by
  omega


theorem d725 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (b+t0 < w+g))
  (h2 : ((b+(b+(a+b+t0))) < 2*(((w+t0)))))
  (h3 : (g < w+a)) : False := by
  omega


theorem d727 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (b+((g+a+t0)) < ((w+t0))))
  (h2 : (0 < a))
  (h3 : (w < b))
  (h4 : ((b+(a+b+t0)) < 2*((w+t0)))) : False := by
  omega


theorem d730 (a b g t0 t2 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+(((g+a+t0)))))
  (h2 : (w < b))
  (h3 : (g ≤ b)) : False := by
  omega


theorem d732 (a b g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (g ≤ b))
  (h2 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+(((g+a+t0)))))
  (h3 : (b+t0 < w+g)) : False := by
  omega


theorem d735 (a b g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (b+t0 < w+g))
  (h2 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+((((g+a+t0))))))
  (h3 : (g ≤ b)) : False := by
  omega


theorem d737 (a b g t0 t2 w : Nat)
  (h0 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+((((g+a+t0))))))
  (h1 : (b+t0 < w+g))
  (h2 : (g ≤ b))
  (h3 : (w < b)) : False := by
  omega


theorem d739 (a b g t0 t2 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+((((g+a+t0))))))
  (h2 : (w < b))
  (h3 : (g ≤ b)) : False := by
  omega


theorem d741 (a b g t0 t2 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (w < b))
  (h2 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+((((g+a+t0))))))
  (h3 : (g ≤ b)) : False := by
  omega


theorem d743 (a b g t0 t2 w : Nat)
  (h0 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+((((g+a+t0))))))
  (h1 : (g ≤ b))
  (h2 : (b+t0 < w+g))
  (h3 : (w < b)) : False := by
  omega


theorem d745 (a b g t0 t2 w : Nat)
  (h0 : (g ≤ b))
  (h1 : (b+t0 < w+g))
  (h2 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+((((g+a+t0))))))
  (h3 : (w < b)) : False := by
  omega


theorem d747 (a b g t0 t2 w : Nat)
  (h0 : (g ≤ b))
  (h1 : (b+t0 < w+g))
  (h2 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+(((g+a+t0)))))
  (h3 : (w < b)) : False := by
  omega


theorem d749 (a b d g t0 t2 t3 w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(b+(a+b+t0))+t2) ≤ t3))
  (h2 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h3 : (b+t0 < w+g))
  (h4 : (0 < a))
  (h5 : (3*(((w+t0))+t2)+t3+2*(((d+t0))+t2) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*((((w+t0))+t2)+t3) < 2*(b+(b+(a+b+t0))+t2) ∨ 3*((((w+t0))+t2)+t3)+2*(((d+t0))+t2) < 2*(b+(b+(b+(a+b+t0))+t2)+(((g+a+t0))))))
  (h6 : ((b+(a+b+t0)) ≤ t2))
  (h7 : (g < w+a)) : False := by
  omega


theorem d751 (a b g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (g ≤ b))
  (h2 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+(((g+a+t0)))))
  (h3 : (b+t0 < w+g)) : False := by
  omega


theorem d753 (a b d g t0 t2 t3 w : Nat)
  (h0 : ((b+(a+b+t0)) ≤ t2))
  (h1 : (b+t0 < w+g))
  (h2 : (g < w+a))
  (h3 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h4 : (w < b))
  (h5 : (0 < a))
  (h6 : (3*(((w+t0))+t2)+t3+2*(((d+t0))+t2) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*((((w+t0))+t2)+t3) < 2*(b+(b+(a+b+t0))+t2) ∨ 3*((((w+t0))+t2)+t3)+2*(((d+t0))+t2) < 2*(b+(b+(b+(a+b+t0))+t2)+(((g+a+t0))))))
  (h7 : (b ≤ t3)) : False := by
  omega


theorem d755 (a b d g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h2 : (0 < a))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (3*(((w+t0))+t2)+(((g+a+t0)))+2*(((d+t0))+t2) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((w+t0))+t2)+(((g+a+t0))) < 2*(b+(b+(a+b+t0))+t2)))
  (h5 : (g < w+a))
  (h6 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h7 : (b+t0 < w+g)) : False := by
  omega


theorem d757 (a b g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+(((g+a+t0)))))
  (h2 : (b+t0 < w+g))
  (h3 : (g ≤ b)) : False := by
  omega


theorem d759 (a b g t0 t2 w : Nat)
  (h0 : (g ≤ b))
  (h1 : (w < b))
  (h2 : (b+t0 < w+g))
  (h3 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+(((g+a+t0))))) : False := by
  omega


theorem d761 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : (b+((g+a+t0)) < ((w+t0)))) : False := by
  omega


theorem d763 (a b g t0 t2 w : Nat)
  (h0 : ((b+(a+b+t0))+t2 < ((w+t0))+((g+a+t0))))
  (h1 : (b+t0 < w+g))
  (h2 : (b ≤ t2))
  (h3 : (g ≤ b))
  (h4 : (w < b)) : False := by
  omega


theorem d765 (a b g t0 w : Nat)
  (h0 : (b+((g+a+t0)) < ((w+t0))))
  (h1 : (b+t0 < w+g))
  (h2 : (w < b))
  (h3 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h4 : (0 < a)) : False := by
  omega


theorem d767 (a b g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (b+t0 < w+g))
  (h2 : (b+((g+a+t0)) < ((w+t0))))
  (h3 : (w < b))
  (h4 : ((b+(a+b+t0)) < 2*((w+t0)))) : False := by
  omega


theorem d771 (a b g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (b+t0 < w+g))
  (h2 : (((g+a+t0)) < ((w+t0))))
  (h3 : (w < b))
  (h4 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h5 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) < ((((w+t0))+((g+a+t0))+b))+b)) : False := by
  omega


theorem d773 (a b g t0 w : Nat)
  (h0 : (((g+a+t0)) < ((w+t0))))
  (h1 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h2 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) < ((((w+t0))+((g+a+t0))+b))+b))
  (h3 : (0 < a))
  (h4 : (b+t0 < w+g))
  (h5 : (w < b)) : False := by
  omega


theorem d775 (a b g t0 w : Nat)
  (h0 : (((g+a+t0)) < ((w+t0))))
  (h1 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h2 : (((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < 2*(((((w+t0))+((g+a+t0))+b)))))
  (h3 : (w < b))
  (h4 : (b+t0 < w+g))
  (h5 : (0 < a)) : False := by
  omega


theorem d777 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h2 : (((g+a+t0)) < ((w+t0))))
  (h3 : (b+t0 < w+g))
  (h4 : (0 < a))
  (h5 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) < ((((w+t0))+((g+a+t0))+b))+b)) : False := by
  omega


theorem d779 (a b d g t0 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (((g+a+t0)) < ((w+t0))))
  (h2 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h3 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) ≤ t4))
  (h4 : (3*((((w+t0))+((g+a+t0))+b))+t4+2*((((d+t0))+b)) < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) ∨ 3*(((((w+t0))+((g+a+t0))+b))+t4) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) ∨ 3*(((((w+t0))+((g+a+t0))+b))+t4)+2*((((d+t0))+b)) < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+b)))
  (h5 : (w < b))
  (h6 : (b+t0 < w+g)) : False := by
  omega


theorem d781 (a b g t0 w : Nat)
  (h0 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : (b+t0 < w+g))
  (h4 : (((g+a+t0)) < ((w+t0))))
  (h5 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) < ((((w+t0))+((g+a+t0))+b))+b)) : False := by
  omega


theorem d784 (a b d g t0 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h2 : (w < b))
  (h3 : (((g+a+t0)) < ((w+t0))))
  (h4 : (3*((((w+t0))+((g+a+t0))+b))+t4+2*((((d+t0))+b)) < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) ∨ 3*(((((w+t0))+((g+a+t0))+b))+t4) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) ∨ 3*(((((w+t0))+((g+a+t0))+b))+t4)+2*((((d+t0))+b)) < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+b)))
  (h5 : (b+t0 < w+g))
  (h6 : ((((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)) < 2*((((((w+t0))+((g+a+t0))+b))+t4)))) : False := by
  omega


theorem d786 (a b d g t0 t4 w : Nat)
  (h0 : ((((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)) < 2*((((((w+t0))+((g+a+t0))+b))+t4))))
  (h1 : (0 < a))
  (h2 : (b+t0 < w+g))
  (h3 : (((g+a+t0)) < ((w+t0))))
  (h4 : (w < b))
  (h5 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h6 : (3*((((w+t0))+((g+a+t0))+b))+t4+2*((((d+t0))+b)) < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) ∨ 3*(((((w+t0))+((g+a+t0))+b))+t4) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) ∨ 3*(((((w+t0))+((g+a+t0))+b))+t4)+2*((((d+t0))+b)) < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+b))) : False := by
  omega


theorem d788 (a b g t0 t4 t5 w : Nat)
  (h0 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h1 : (((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4) ≤ t5))
  (h2 : (w < b))
  (h3 : (b+t0 < w+g))
  (h4 : (0 < a))
  (h5 : (((g+a+t0)) < ((w+t0))))
  (h6 : (((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+t5 < (((((w+t0))+((g+a+t0))+b))+t4)+b)) : False := by
  omega


theorem d790 (a b d g t0 t4 w : Nat)
  (h0 : (w < b))
  (h1 : ((((b+(a+b+t0)))) ≤ t4))
  (h2 : (0 < a))
  (h3 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h4 : (((g+a+t0)) < ((w+t0))))
  (h5 : (3*(((((w+t0))+((g+a+t0))+b))+t4)+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)+b+2*(((((d+t0))+b))+t4) < 2*(((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)) ∨ 3*((((((w+t0))+((g+a+t0))+b))+t4)+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4))+b < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4))) : False := by
  omega


theorem d792 (a b d g t0 t4 w : Nat)
  (h0 : (3*(((((w+t0))+((g+a+t0))+b))+t4)+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)+b+2*(((((d+t0))+b))+t4) < 2*(((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)) ∨ 3*((((((w+t0))+((g+a+t0))+b))+t4)+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4))+b < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)))
  (h1 : (((g+a+t0)) < ((w+t0))))
  (h2 : ((((b+(a+b+t0)))) ≤ t4))
  (h3 : (w < b))
  (h4 : (0 < a))
  (h5 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0)))) : False := by
  omega


theorem d795 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < 2*(((((w+t0))+((g+a+t0))+b))+b)))
  (h3 : (b+t0 < w+g))
  (h4 : ((((((b+(a+b+t0)))))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))) < 2*((((((w+t0))+((g+a+t0))+b))+b))))
  (h5 : (((g+a+t0)) < ((w+t0)))) : False := by
  omega


theorem d797 (a b g t0 w : Nat)
  (h0 : (((g+a+t0)) < ((w+t0))))
  (h1 : ((((((b+(a+b+t0)))))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))) < 2*((((((w+t0))+((g+a+t0))+b))+b))))
  (h2 : (b+t0 < w+g))
  (h3 : (0 < a))
  (h4 : (w < b))
  (h5 : (((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < 2*(((((w+t0))+((g+a+t0))+b))+b))) : False := by
  omega


theorem d799 (a b g t0 w : Nat)
  (h0 : ((((((w+t0))+((g+a+t0))+b))+b) < ((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))))
  (h1 : (((((b+(a+b+t0)))))+((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < (((((w+t0))+((g+a+t0))+b))+b))) : False := by
  omega


theorem d801 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < 2*(((((w+t0))+((g+a+t0))+b))+b)))
  (h2 : (((g+a+t0)) < ((w+t0))))
  (h3 : (((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < (((((w+t0))+((g+a+t0))+b))+b) ∨ ((((b+(a+b+t0)))))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < (((((w+t0))+((g+a+t0))+b))+b)+((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))))
  (h4 : (w < b))
  (h5 : (0 < a)) : False := by
  omega


theorem d803 (a b g t0 w : Nat)
  (h0 : (((((b+(a+b+t0)))))+((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < (((((w+t0))+((g+a+t0))+b))+b)))
  (h1 : ((((((w+t0))+((g+a+t0))+b))+b) < ((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))))) : False := by
  omega


theorem d805 (a b g t0 t5 w : Nat)
  (h0 : (w < b))
  (h1 : (((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+t5 < (((((w+t0))+((g+a+t0))+b))+b)+((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))))
  (h2 : (((g+a+t0)) < ((w+t0))))
  (h3 : (((((b+(a+b+t0))))) ≤ t5))
  (h4 : (0 < a)) : False := by
  omega


theorem d807 (a b g t0 w : Nat)
  (h0 : ((((((w+t0))+((g+a+t0))+b))+b) < ((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))))
  (h1 : (((((b+(a+b+t0)))))+((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < (((((w+t0))+((g+a+t0))+b))+b))) : False := by
  omega


end Five.Cuts.Elems
