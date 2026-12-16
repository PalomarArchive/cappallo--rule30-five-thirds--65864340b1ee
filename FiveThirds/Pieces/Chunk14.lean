module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d2253 (a b d g t0 t6 w : Nat)
  (h0 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))) < ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (h3 : (0 < a))
  (h4 : (a ≤ t0))
  (h5 : (a+g < w))
  (h6 : (b < (w+t0)+g))
  (h7 : ((((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6) ∨ (((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6)+(((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6))) : False := by
  omega


theorem d2255 (a b d g t0 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : ((((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6) ∨ (((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6)+(((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6)))
  (h2 : (a+g < w))
  (h3 : (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))) < ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (h6 : (a ≤ t0))
  (h7 : (b < (w+t0)+g)) : False := by
  omega


theorem d2257 (a b d g t0 t6 w : Nat)
  (h0 : ((((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6)))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (a ≤ t0))
  (h3 : (0 < a))
  (h4 : (a+g < w))
  (h5 : (b < (w+t0)+g)) : False := by
  omega


theorem d2259 (a b d g t0 t6 w : Nat)
  (h0 : (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))) < ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (h1 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (h2 : (a ≤ t0))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (0 < a))
  (h6 : (a+g < w))
  (h7 : ((((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6) ∨ (((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6)+(((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6))) : False := by
  omega


theorem d2261 (a b d g t0 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : ((((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6)))
  (h2 : (a+g < w))
  (h3 : (a ≤ t0))
  (h4 : (b < (w+t0)+g))
  (h5 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0))) : False := by
  omega


theorem d2263 (a b d g t0 t6 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (a ≤ t0))
  (h2 : ((((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6)))
  (h3 : (0 < a))
  (h4 : (a+g < w))
  (h5 : (b < (w+t0)+g)) : False := by
  omega


theorem d2265 (a b g t0 t6 w : Nat)
  (h0 : ((((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6)))
  (h1 : (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))) < ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))) : False := by
  omega


theorem d2267 (a b g t0 t6 w : Nat)
  (h0 : ((((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6)))
  (h1 : (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))) < ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))) : False := by
  omega


theorem d2269 (a b g t0 w : Nat)
  (h0 : (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))) < ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (h1 : (((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))))) : False := by
  omega


theorem d2271 (a b d g t0 w : Nat)
  (h0 : (3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+2*((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) < 2*(((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))) ∨ 3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) < 2*((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))) : False := by
  omega


theorem d2273 (a b d g t0 w : Nat)
  (h0 : (3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+2*((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) < 2*(((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))) ∨ 3*(((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) < 2*((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))) : False := by
  omega


theorem d2275 (a b d g t0 w : Nat)
  (h0 : (3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+2*((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) < 2*(((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))) ∨ 3*(((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) < 2*((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))))) : False := by
  omega


theorem d2277 (a b d g t0 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (0 < a))
  (h3 : (a+g < w))
  (h4 : (b < (w+t0)+g))
  (h5 : ((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))) : False := by
  omega


theorem d2279 (a b d g t0 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (b < (w+t0)+g))
  (h2 : ((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (a+g < w))
  (h5 : (0 < a)) : False := by
  omega


theorem d2281 (a b d g t0 t4 w : Nat)
  (h0 : ((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))) ≤ t4))
  (h1 : (0 < a))
  (h2 : (a ≤ t0))
  (h3 : (3*((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))+t4+2*((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))) < 2*(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))) ∨ 3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))+t4) < 2*(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))) ∨ 3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))+t4)+2*((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))) < 2*(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))))))
  (h4 : (a+g < w))
  (h5 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h6 : (b < (w+t0)+g)) : False := by
  omega


theorem d2283 (a b d g t0 t4 w : Nat)
  (h0 : (b < (w+t0)+g))
  (h1 : ((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))+t4 < ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0))))))
  (h2 : (((b+(b+(a+b+t0)+(a+b+t0)))) ≤ t4))
  (h3 : (a ≤ t0))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (0 < a))
  (h6 : (a+g < w)) : False := by
  omega


theorem d2285 (a b d g t0 w : Nat)
  (h0 : (3*((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0))))+2*((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))) < 2*(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))) ∨ 3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(a+b+t0)+(a+b+t0)))) < 2*(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2287 (a b d g t0 w : Nat)
  (h0 : (3*((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0))))+2*((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))) < 2*(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))) ∨ 3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(a+b+t0)+(a+b+t0)))) < 2*(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2289 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))) < (((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))
  (h1 : ((((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))) < (((w+t0)+g+(a+b+t0))))) : False := by
  omega


theorem d2291 (a b d g t0 t2 w : Nat)
  (h0 : (a+g < w))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : ((b+(a+b+t0)+(a+b+t0)) ≤ t2))
  (h3 : (a ≤ t0))
  (h4 : (b < (w+t0)+g))
  (h5 : (0 < a))
  (h6 : (3*((w+t0)+g+(a+b+t0))+t2+2*((d+t0)+(a+b+t0)) < 2*(b+(b+(a+b+t0)+(a+b+t0))) ∨ 3*(((w+t0)+g+(a+b+t0))+t2) < 2*(b+(a+b+t0)+(a+b+t0)) ∨ 3*(((w+t0)+g+(a+b+t0))+t2)+2*((d+t0)+(a+b+t0)) < 2*(b+(b+(a+b+t0)+(a+b+t0))+((a+b+t0))))) : False := by
  omega


theorem d2293 (a b d g t0 t2 w : Nat)
  (h0 : (b ≤ t2))
  (h1 : ((b+(a+b+t0)+(a+b+t0))+t2 < ((w+t0)+g+(a+b+t0))+((a+b+t0))))
  (h2 : (0 < a))
  (h3 : (a+g < w))
  (h4 : (a ≤ t0))
  (h5 : (b < (w+t0)+g))
  (h6 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0))) : False := by
  omega


theorem d2295 (a b d g t0 w : Nat)
  (h0 : (3*((w+t0)+g+(a+b+t0))+b+((a+b+t0))+2*((d+t0)+(a+b+t0)) < 2*(b+(b+(a+b+t0)+(a+b+t0))) ∨ 3*(((w+t0)+g+(a+b+t0))+b)+((a+b+t0)) < 2*(b+(a+b+t0)+(a+b+t0))))
  (h1 : (0 < a))
  (h2 : (a ≤ t0))
  (h3 : (a+g < w))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (b < (w+t0)+g)) : False := by
  omega


theorem d2297 (a b d g t0 w : Nat)
  (h0 : (a+g < w))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (b < (w+t0)+g))
  (h3 : (0 < a))
  (h4 : (3*((w+t0)+g+(a+b+t0))+b+((a+b+t0))+2*((d+t0)+(a+b+t0)) < 2*(b+(b+(a+b+t0)+(a+b+t0))) ∨ 3*(((w+t0)+g+(a+b+t0))+b)+((a+b+t0)) < 2*(b+(a+b+t0)+(a+b+t0))))
  (h5 : (a ≤ t0)) : False := by
  omega


theorem d2299 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (b < (w+t0)+g))
  (h2 : (a ≤ t0))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (g+(a+b+t0) < (w+t0))) : False := by
  omega


theorem d2303 (a b g w : Nat)
  (h0 : ((b+(a+b+a)) < ((w+g+a))+a))
  (h1 : (g < w))
  (h2 : (w < b)) : False := by
  omega


theorem d2305 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(a+b+a)) < ((w+g+a))+a))
  (h2 : (g < w)) : False := by
  omega


theorem d2307 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h2 : (w < b))
  (h3 : ((b+(b+(a+b+a))) < 2*(((w+g+a)))))
  (h4 : (g < w))
  (h5 : (a < b)) : False := by
  omega


theorem d2309 (a b g w : Nat)
  (h0 : ((b+(a+b+a)) < ((w+g+a))+a))
  (h1 : (w < b))
  (h2 : (g < w)) : False := by
  omega


theorem d2313 (a b d f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : (g < w))
  (h3 : (w < b))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((b+(b+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+f2))
  (h6 : (f2 ≤ a+t2))
  (h7 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h8 : (b < w+g)) : False := by
  omega


theorem d2315 (a b d f2 g t2 w : Nat)
  (h0 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h1 : (b < w+g))
  (h2 : (f2 ≤ a+t2))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (g < w))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : ((b+(b+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+f2))
  (h7 : (w < b))
  (h8 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a))) : False := by
  omega


theorem d2317 (a b d g t2 w : Nat)
  (h0 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h1 : (b < w+g))
  (h2 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h3 : (w < b))
  (h4 : ((b+(a+b+a)) ≤ t2))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : (g < w))
  (h7 : ((b+(b+(b+(b+(a+b+a))+t2))) < 2*(((((w+g+a))+t2))))) : False := by
  omega


theorem d2319 (a b d f2 g t2 w : Nat)
  (h0 : ((b+(b+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+f2))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : (f2 ≤ a+t2))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : (b < w+g))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : ((b+(a+b+a)) ≤ t2))
  (h8 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a))) : False := by
  omega


theorem d2321 (a b d f2 g t2 t4 w : Nat)
  (h0 : (f2 ≤ a+t2))
  (h1 : (g < w))
  (h2 : (3*((((w+g+a))+t2))+t4+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+t4) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*(((((w+g+a))+t2))+t4)+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))+f2)))
  (h3 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(b+(b+(a+b+a))+t2)) ≤ t4))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : (w < b))
  (h8 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h9 : (b < w+g)) : False := by
  omega


theorem d2323 (a b d f2 g t2 t4 w : Nat)
  (h0 : (g < w))
  (h1 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h2 : ((b+(b+(b+(a+b+a))+t2))+t4 < ((((w+g+a))+t2))+f2))
  (h3 : (b ≤ t4))
  (h4 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h5 : (f2 ≤ a+t2))
  (h6 : (w < b))
  (h7 : (a < b)) : False := by
  omega


theorem d2326 (a b d f2 g t2 t4 w : Nat)
  (h0 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h1 : (3*((((w+g+a))+t2))+t4+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+t4) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*(((((w+g+a))+t2))+t4)+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))+f2)))
  (h2 : (f2 ≤ a+t2))
  (h3 : (w < b))
  (h4 : ((((b+(b+(b+(a+b+a))+t2)))+(b+(b+(b+(b+(a+b+a))+t2))+t4)) < 2*((((((w+g+a))+t2))+t4))))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h7 : (g < w))
  (h8 : ((w+g+a) < (a+b+a)))
  (h9 : (b < w+g)) : False := by
  omega


theorem d2328 (a b d f2 g t2 t4 w : Nat)
  (h0 : (b < w+g))
  (h1 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h2 : (3*((((w+g+a))+t2))+t4+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+t4) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*(((((w+g+a))+t2))+t4)+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))+f2)))
  (h3 : (f2 ≤ a+t2))
  (h4 : (w < b))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (g < w))
  (h8 : ((((b+(b+(b+(a+b+a))+t2)))+(b+(b+(b+(b+(a+b+a))+t2))+t4)) < 2*((((((w+g+a))+t2))+t4))))
  (h9 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d2330 (a b f2 g t2 t4 t5 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : (f2 ≤ a+t2))
  (h4 : ((b+(b+(b+(b+(a+b+a))+t2))+t4) ≤ t5))
  (h5 : (g < w))
  (h6 : (((b+(b+(b+(a+b+a))+t2)))+t5 < (((((w+g+a))+t2))+t4)+f2)) : False := by
  omega


theorem d2332 (a b d f2 g t2 t4 w : Nat)
  (h0 : (3*(((((w+g+a))+t2))+t4)+(b+(b+(b+(b+(a+b+a))+t2))+t4)+f2+2*(((((d+a))+t2))+t4) < 2*(((b+(b+(b+(a+b+a))+t2)))+(b+(b+(b+(b+(a+b+a))+t2))+t4)) ∨ 3*((((((w+g+a))+t2))+t4)+(b+(b+(b+(b+(a+b+a))+t2))+t4))+f2 < 2*(b+(b+(b+(b+(a+b+a))+t2))+t4)))
  (h1 : (b < w+g))
  (h2 : (b ≤ t4))
  (h3 : ((b+(a+b+a)) ≤ t2))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (a+(b+(a+b+a)) ≤ f2)) : False := by
  omega


theorem d2334 (a b d f2 g t2 t4 w : Nat)
  (h0 : (b ≤ t4))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (b < w+g))
  (h5 : (3*(((((w+g+a))+t2))+t4)+(b+(b+(b+(b+(a+b+a))+t2))+t4)+f2+2*(((((d+a))+t2))+t4) < 2*(((b+(b+(b+(a+b+a))+t2)))+(b+(b+(b+(b+(a+b+a))+t2))+t4)) ∨ 3*((((((w+g+a))+t2))+t4)+(b+(b+(b+(b+(a+b+a))+t2))+t4))+f2 < 2*(b+(b+(b+(b+(a+b+a))+t2))+t4))) : False := by
  omega


theorem d2341 (a b d f2 g t2 w : Nat)
  (h0 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (a+(b+(a+b+a)) ≤ f2))
  (h3 : ((b+(a+b+a)) ≤ t2))
  (h4 : (w < b))
  (h5 : (b < w+g))
  (h6 : (g < w))
  (h7 : ((b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))) < 2*((((((((((w+g+a))+t2))+f2)))))))) : False := by
  omega


theorem d2343 (a b d f2 g t2 w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : ((b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))) < 2*((((((((((w+g+a))+t2))+f2))))))))
  (h3 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (g < w))
  (h6 : (a+(b+(a+b+a)) ≤ f2))
  (h7 : (b < w+g)) : False := by
  omega


theorem d2345 (a b f2 g t2 w : Nat)
  (h0 : (b+((((((b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2)))))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2347 (a b d f2 g t2 t9 w : Nat)
  (h0 : ((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ≤ t9))
  (h1 : (a+(b+(a+b+a)) ≤ f2))
  (h2 : (g < w))
  (h3 : (b < w+g))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (3*(((((((((w+g+a))+t2))+f2)))))+t9+2*(((((((((d+a))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))) ∨ 3*((((((((((w+g+a))+t2))+f2)))))+t9) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*((((((((((w+g+a))+t2))+f2)))))+t9)+2*(((((((((d+a))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))))))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : (w < b)) : False := by
  omega


theorem d2349 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+((((((b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2))))))) : False := by
  omega


theorem d2352 (a b d f2 g t2 t9 w : Nat)
  (h0 : (g < w))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (a < b))
  (h3 : (3*(((((((((w+g+a))+t2))+f2)))))+t9+2*(((((((((d+a))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))) ∨ 3*((((((((((w+g+a))+t2))+f2)))))+t9) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*((((((((((w+g+a))+t2))+f2)))))+t9)+2*(((((((((d+a))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))))))
  (h4 : (b < w+g))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h7 : ((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9 < (((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2)))))))))
  (h8 : ((((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))+(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9)) < 2*(((((((((((w+g+a))+t2))+f2)))))+t9)))) : False := by
  omega


theorem d2354 (a b d f2 g t2 t9 w : Nat)
  (h0 : (a < b))
  (h1 : (g < w))
  (h2 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h3 : (3*(((((((((w+g+a))+t2))+f2)))))+t9+2*(((((((((d+a))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))) ∨ 3*((((((((((w+g+a))+t2))+f2)))))+t9) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*((((((((((w+g+a))+t2))+f2)))))+t9)+2*(((((((((d+a))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))))))
  (h4 : (b < w+g))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : ((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9 < (((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2)))))))))
  (h7 : ((w+g+a) < (a+b+a)))
  (h8 : ((((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))+(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9)) < 2*(((((((((((w+g+a))+t2))+f2)))))+t9)))) : False := by
  omega


theorem d2356 (a b f2 g t2 t9 w : Nat)
  (h0 : (b < w+g))
  (h1 : (w < b))
  (h2 : (((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))+(((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9) < ((((((((((w+g+a))+t2))+f2)))))+t9)))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (f2 ≤ a+t2))
  (h5 : (g < w)) : False := by
  omega


theorem d2358 (a b d f2 g t2 t9 w : Nat)
  (h0 : (g < w))
  (h1 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h2 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h3 : (b < w+g))
  (h4 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h5 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : ((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9 < (((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2)))))))))
  (h8 : (a < b))
  (h9 : ((((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9) < ((((((((((w+g+a))+t2))+f2)))))+t9) ∨ ((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))+(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9) < ((((((((((w+g+a))+t2))+f2)))))+t9)+(((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9))) : False := by
  omega


theorem d2360 (a b f2 g t2 t9 w : Nat)
  (h0 : (((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))+(((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9) < ((((((((((w+g+a))+t2))+f2)))))+t9)))
  (h1 : (f2 ≤ a+t2))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : (w < b))
  (h4 : (b < w+g))
  (h5 : (g < w)) : False := by
  omega


theorem d2362 (a b f2 g t2 t9 w : Nat)
  (h0 : (g < w))
  (h1 : (b < w+g))
  (h2 : (w < b))
  (h3 : (((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))+(((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9) < ((((((((((w+g+a))+t2))+f2)))))+t9)))
  (h4 : (f2 ≤ a+t2))
  (h5 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d2364 (a b f2 g t2 t9 w : Nat)
  (h0 : ((((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9) < ((((((((((w+g+a))+t2))+f2)))))+t9)))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2366 (a b f2 g t2 t9 w : Nat)
  (h0 : ((((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9) < ((((((((((w+g+a))+t2))+f2)))))+t9)))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2368 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+((((((b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2))))))) : False := by
  omega


theorem d2370 (a b f2 g t2 w : Nat)
  (h0 : (b+((((((b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2)))))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2372 (a b f2 g t2 w : Nat)
  (h0 : (((((((b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2)))))))
  (h1 : (b < w+g))
  (h2 : (((((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2)))))))+b) < (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+b)))
  (h3 : ((b+(a+b+a)) ≤ t2))
  (h4 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d2374 (a b f2 g t2 w : Nat)
  (h0 : (((((((b+(b+(b+(a+b+a))+t2)))))))+b < (((((((((w+g+a))+t2))+f2)))))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2377 (a b f2 g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2))))) ∨ ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2))))))+b)))
  (h2 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h3 : (a < b))
  (h4 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h5 : (b < w+g))
  (h6 : (g < w)) : False := by
  omega


theorem d2379 (a b f2 g t2 w : Nat)
  (h0 : (w < b))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h2 : (g < w))
  (h3 : (((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2))))) ∨ ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2))))))+b)))
  (h4 : (a < b))
  (h5 : (b < w+g))
  (h6 : (b+f2 < ((w+g+a))+(b+(a+b+a)))) : False := by
  omega


theorem d2381 (a b f2 g t2 w : Nat)
  (h0 : (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2)))))))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (f2 ≤ a+t2))
  (h5 : (b < w+g)) : False := by
  omega


theorem d2383 (a b f2 g t2 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h3 : (g < w))
  (h4 : (((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2))))) ∨ ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2))))))+b)))
  (h5 : (b < w+g))
  (h6 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2385 (a b f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (f2 ≤ a+t2))
  (h2 : (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2)))))))
  (h3 : (g < w))
  (h4 : (w < b))
  (h5 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d2387 (a b f2 g t2 w : Nat)
  (h0 : (g < w))
  (h1 : (b < w+g))
  (h2 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h3 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h4 : (((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2))))) ∨ ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) < (((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2))))))+b)))
  (h5 : (a < b))
  (h6 : (w < b)) : False := by
  omega


theorem d2389 (a b f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (f2 ≤ a+t2))
  (h2 : (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2)))))))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (w < b))
  (h5 : (g < w)) : False := by
  omega


theorem d2391 (a b f2 g t2 w : Nat)
  (h0 : (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2)))))))
  (h1 : (w < b))
  (h2 : (f2 ≤ a+t2))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (b < w+g))
  (h5 : (g < w)) : False := by
  omega


theorem d2393 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2))))))) : False := by
  omega


theorem d2395 (a b f2 g t2 w : Nat)
  (h0 : (((((((b+(b+(b+(a+b+a))+t2))))))+b) < (((((((((w+g+a))+t2))+f2)))))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2397 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+(((((b+(b+(b+(a+b+a))+t2)))))) < ((((((((w+g+a))+t2))+f2)))))) : False := by
  omega


theorem d2399 (a b d f2 g t2 t8 w : Nat)
  (h0 : (g < w))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : (w < b))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (3*((((((((w+g+a))+t2))+f2))))+t8+2*((((((((d+a))+t2)))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*(((((((((w+g+a))+t2))+f2))))+t8) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) ∨ 3*(((((((((w+g+a))+t2))+f2))))+t8)+2*((((((((d+a))+t2)))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))))))
  (h5 : (a+(b+(a+b+a)) ≤ f2))
  (h6 : (b < w+g))
  (h7 : ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) ≤ t8)) : False := by
  omega


theorem d2401 (a b f2 g t2 w : Nat)
  (h0 : (b+(((((b+(b+(b+(a+b+a))+t2)))))) < ((((((((w+g+a))+t2))+f2))))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2404 (a b d f2 g t2 t8 w : Nat)
  (h0 : (b < w+g))
  (h1 : (3*((((((((w+g+a))+t2))+f2))))+t8+2*((((((((d+a))+t2)))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*(((((((((w+g+a))+t2))+f2))))+t8) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) ∨ 3*(((((((((w+g+a))+t2))+f2))))+t8)+2*((((((((d+a))+t2)))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))))))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : (g < w))
  (h4 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : (a < b))
  (h7 : ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8 < ((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2))))))))
  (h8 : ((((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8)) < 2*((((((((((w+g+a))+t2))+f2))))+t8)))) : False := by
  omega


theorem d2406 (a b d f2 g t2 t8 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (3*((((((((w+g+a))+t2))+f2))))+t8+2*((((((((d+a))+t2)))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*(((((((((w+g+a))+t2))+f2))))+t8) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) ∨ 3*(((((((((w+g+a))+t2))+f2))))+t8)+2*((((((((d+a))+t2)))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))))))
  (h3 : ((((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8)) < 2*((((((((((w+g+a))+t2))+f2))))+t8))))
  (h4 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h5 : (g < w))
  (h6 : ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8 < ((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2))))))))
  (h7 : (a < b))
  (h8 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b)) : False := by
  omega


theorem d2408 (a b f2 g t2 t8 w : Nat)
  (h0 : (w < b))
  (h1 : (f2 ≤ a+t2))
  (h2 : (g < w))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))+b+t8) < (((((((((w+g+a))+t2))+f2))))+t8)))
  (h5 : (b < w+g)) : False := by
  omega


theorem d2410 (a b d f2 g t2 t8 w : Nat)
  (h0 : ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8 < ((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2))))))))
  (h1 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h2 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h3 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h4 : (b < w+g))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : (g < w))
  (h8 : (a < b))
  (h9 : (((((((b+(b+(b+(a+b+a))+t2))))))+b+t8) < (((((((((w+g+a))+t2))+f2))))+t8) ∨ ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8) < (((((((((w+g+a))+t2))+f2))))+t8)+((((((b+(b+(b+(a+b+a))+t2))))))+b+t8))) : False := by
  omega


theorem d2412 (a b f2 g t2 t8 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))+b+t8) < (((((((((w+g+a))+t2))+f2))))+t8)))
  (h3 : (f2 ≤ a+t2))
  (h4 : (g < w))
  (h5 : ((w+g+a) < (a+b+a))) : False := by
  omega


end Five.Cuts.Elems
