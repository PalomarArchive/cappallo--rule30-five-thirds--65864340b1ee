module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d809 (a b g t0 w : Nat)
  (h0 : (((((b+(a+b+t0)))))+((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < (((((w+t0))+((g+a+t0))+b))+b)))
  (h1 : ((((((w+t0))+((g+a+t0))+b))+b) < ((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))))) : False := by
  omega


theorem d811 (a b g t0 w : Nat)
  (h0 : (((g+a+t0)) < ((w+t0))))
  (h1 : (b+t0 < w+g))
  (h2 : (((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) < (((((w+t0))+((g+a+t0))+b))+b)))
  (h3 : (0 < a))
  (h4 : (w < b))
  (h5 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0)))) : False := by
  omega


theorem d813 (a b g t0 w : Nat)
  (h0 : (((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+((((b+(a+b+t0))))) < (((((w+t0))+((g+a+t0))+b))+b)))
  (h1 : ((((((w+t0))+((g+a+t0))+b))+b) < ((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))))) : False := by
  omega


theorem d815 (a b g t0 w : Nat)
  (h0 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h1 : (((g+a+t0)) < ((w+t0))))
  (h2 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) < ((((w+t0))+((g+a+t0))+b))+b))
  (h3 : (w < b))
  (h4 : (0 < a))
  (h5 : (b+t0 < w+g)) : False := by
  omega


theorem d817 (a b g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (b+t0 < w+g))
  (h2 : (w < b))
  (h3 : (((g+a+t0)) < ((w+t0))))
  (h4 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) < ((((w+t0))+((g+a+t0))+b))+b))
  (h5 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0)))) : False := by
  omega


theorem d819 (a b d g t0 t3 w : Nat)
  (h0 : (3*(((w+t0))+((g+a+t0))+b)+t3+2*(((d+t0))+b) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) ∨ 3*((((w+t0))+((g+a+t0))+b)+t3) < 2*(b+(b+(a+b+t0))+b) ∨ 3*((((w+t0))+((g+a+t0))+b)+t3)+2*(((d+t0))+b) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)+b)))
  (h1 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h2 : (w < b))
  (h3 : (b+t0 < w+g))
  (h4 : (((g+a+t0)) < ((w+t0))))
  (h5 : ((b+(b+(a+b+t0))+b) ≤ t3))
  (h6 : (0 < a)) : False := by
  omega


theorem d821 (a b g t0 t3 w : Nat)
  (h0 : ((b+(b+(a+b+t0))+b)+t3 < (((w+t0))+((g+a+t0))+b)+b))
  (h1 : (((b+(a+b+t0))) ≤ t3))
  (h2 : (b+t0 < w+g))
  (h3 : (((g+a+t0)) < ((w+t0))))
  (h4 : (0 < a))
  (h5 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h6 : (w < b)) : False := by
  omega


theorem d823 (a b d g t0 w : Nat)
  (h0 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h1 : (((g+a+t0)) < ((w+t0))))
  (h2 : (b+t0 < w+g))
  (h3 : (0 < a))
  (h4 : (3*(((w+t0))+((g+a+t0))+b)+((b+(a+b+t0)))+b+2*(((d+t0))+b) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) ∨ 3*((((w+t0))+((g+a+t0))+b)+((b+(a+b+t0))))+b < 2*(b+(b+(a+b+t0))+b)))
  (h5 : (w < b)) : False := by
  omega


theorem d825 (a b d g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h2 : (3*(((w+t0))+((g+a+t0))+b)+((b+(a+b+t0)))+b+2*(((d+t0))+b) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) ∨ 3*((((w+t0))+((g+a+t0))+b)+((b+(a+b+t0))))+b < 2*(b+(b+(a+b+t0))+b)))
  (h3 : (((g+a+t0)) < ((w+t0))))
  (h4 : (w < b))
  (h5 : (0 < a)) : False := by
  omega


theorem d827 (a b g t0 w : Nat)
  (h0 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h1 : (((g+a+t0))+b < ((w+t0))))
  (h2 : (0 < a))
  (h3 : (b+t0 < w+g))
  (h4 : (((g+a+t0)) < ((w+t0))))
  (h5 : (w < b)) : False := by
  omega


theorem d830 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (((a+b+t0))+((g+a+t0)+b) < ((w+t0))+(b+(a+b+t0))))
  (h2 : ((((a+b+t0))+(b+(a+b+t0))) < 2*(((w+t0)))))
  (h3 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h4 : (0 < a))
  (h5 : (w < b)) : False := by
  omega


theorem d832 (a b g t0 w : Nat)
  (h0 : ((((a+b+t0))+(b+(a+b+t0))) < 2*(((w+t0)))))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h4 : (((a+b+t0))+((g+a+t0)+b) < ((w+t0))+(b+(a+b+t0))))
  (h5 : (b+t0 < w+g)) : False := by
  omega


theorem d834 (a b g t0 w : Nat)
  (h0 : (g < w+a))
  (h1 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h2 : (w < b))
  (h3 : (b+t0 < w+g))
  (h4 : (0 < a))
  (h5 : (((a+b+t0))+((g+a+t0)+b) < ((w+t0)))) : False := by
  omega


theorem d836 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (((g+a+t0)+b) < ((w+t0)) ∨ ((a+b+t0))+(b+(a+b+t0)) < ((w+t0))+((g+a+t0)+b)))
  (h2 : (((a+b+t0))+((g+a+t0)+b) < ((w+t0))+(b+(a+b+t0))))
  (h3 : (w < b))
  (h4 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h5 : (0 < a)) : False := by
  omega


theorem d838 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h2 : (0 < a))
  (h3 : (((a+b+t0))+((g+a+t0)+b) < ((w+t0))))
  (h4 : (g < w+a))
  (h5 : (b+t0 < w+g)) : False := by
  omega


theorem d840 (a b g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : ((b+(a+b+t0))+t2 < ((w+t0))+((g+a+t0)+b)))
  (h2 : (((a+b+t0))+((g+a+t0)+b) < ((w+t0))+(b+(a+b+t0))))
  (h3 : (((a+b+t0)) ≤ t2))
  (h4 : (w < b)) : False := by
  omega


theorem d842 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (g < w+a))
  (h2 : (w < b))
  (h3 : (((a+b+t0))+((g+a+t0)+b) < ((w+t0))))
  (h4 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h5 : (0 < a)) : False := by
  omega


theorem d844 (a b g t0 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (w < b))
  (h2 : (g < w+a))
  (h3 : (0 < a))
  (h4 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h5 : (((a+b+t0))+((g+a+t0)+b) < ((w+t0)))) : False := by
  omega


theorem d846 (a b g t0 w : Nat)
  (h0 : (((g+a+t0)+b) < ((w+t0))))
  (h1 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h2 : (b+t0 < w+g))
  (h3 : (0 < a))
  (h4 : (w < b)) : False := by
  omega


theorem d848 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (((g+a+t0)+b) < ((w+t0))))
  (h2 : (0 < a))
  (h3 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h4 : (b+t0 < w+g)) : False := by
  omega


theorem d850 (a b g t0 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (b+t0 < w+g))
  (h2 : (0 < a))
  (h3 : (w < b))
  (h4 : (b+(g+a+t0) < (w+t0))) : False := by
  omega


theorem d853 (a b d g t0 t1 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (g < w+a))
  (h2 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+((g+a+t0))))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (h5 : (a ≤ t0))
  (h6 : (w < b)) : False := by
  omega


theorem d855 (a b d g t0 t1 w : Nat)
  (h0 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+((g+a+t0))))
  (h1 : (w < b))
  (h2 : (g < w+a))
  (h3 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (h4 : (a ≤ t0))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : (b+t0 < w+g)) : False := by
  omega


theorem d858 (a b g t0 t1 w : Nat)
  (h0 : (w < b))
  (h1 : (a ≤ t0))
  (h2 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+(((g+a+t0)))))
  (h3 : (g < w+a))
  (h4 : (b+t0 < w+g))
  (h5 : ((((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1))) < 2*((((w+t0)+t1))))) : False := by
  omega


theorem d860 (a b g t0 t1 w : Nat)
  (h0 : (w < b))
  (h1 : (a ≤ t0))
  (h2 : (g < w+a))
  (h3 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+(((g+a+t0)))))
  (h4 : ((((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1))) < 2*((((w+t0)+t1)))))
  (h5 : (b+t0 < w+g)) : False := by
  omega


theorem d862 (a b g t0 t1 t3 w : Nat)
  (h0 : ((a+b+t0) ≤ t1))
  (h1 : ((b+(b+(a+b+t0)+t1)) ≤ t3))
  (h2 : (b+t0 < w+g))
  (h3 : (g < w+a))
  (h4 : (a ≤ t0))
  (h5 : (w < b))
  (h6 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+(((g+a+t0)))))
  (h7 : (((b+(a+b+t0)+t1))+t3 < (((w+t0)+t1))+(((g+a+t0))))) : False := by
  omega


theorem d864 (a b d g t0 t1 w : Nat)
  (h0 : (g < w+a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+(((g+a+t0)))))
  (h4 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : (b+t0 < w+g)) : False := by
  omega


theorem d866 (a b d g t0 t1 w : Nat)
  (h0 : (3*(((w+t0)+t1))+(b+(b+(a+b+t0)+t1))+(((g+a+t0)))+2*(((d+t0)+t1)) < 2*(((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1))+(b+(b+(a+b+t0)+t1)))+(((g+a+t0))) < 2*(b+(b+(a+b+t0)+t1))))
  (h1 : (a ≤ t0))
  (h2 : ((a+b+t0) ≤ t1))
  (h3 : (g < w+a))
  (h4 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (h5 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+(((g+a+t0)))))
  (h6 : (w < b)) : False := by
  omega


theorem d868 (a b d g t0 t1 w : Nat)
  (h0 : ((a+b+t0) ≤ t1))
  (h1 : (3*(((w+t0)+t1))+(b+(b+(a+b+t0)+t1))+(((g+a+t0)))+2*(((d+t0)+t1)) < 2*(((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1))+(b+(b+(a+b+t0)+t1)))+(((g+a+t0))) < 2*(b+(b+(a+b+t0)+t1))))
  (h2 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+(((g+a+t0)))))
  (h3 : (w < b))
  (h4 : (g < w+a))
  (h5 : (a ≤ t0))
  (h6 : ((((g+a+t0)))+(b+(b+(a+b+t0)+t1)) < (((w+t0)+t1)))) : False := by
  omega


theorem d870 (a b d g t0 t1 t2 w : Nat)
  (h0 : ((b+(a+b+t0)+t1) ≤ t2))
  (h1 : (g < w+a))
  (h2 : (b+t0 < w+g))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+((g+a+t0))))
  (h5 : (w < b))
  (h6 : (3*((w+t0)+t1)+t2+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+t2) < 2*(b+(a+b+t0)+t1) ∨ 3*(((w+t0)+t1)+t2)+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)+((g+a+t0)))))
  (h7 : (a ≤ t0)) : False := by
  omega


theorem d872 (a b d g t0 t1 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (3*((w+t0)+t1)+t2+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+t2) < 2*(b+(a+b+t0)+t1) ∨ 3*(((w+t0)+t1)+t2)+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)+((g+a+t0)))))
  (h2 : (b+t0 < w+g))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (w < b))
  (h5 : (g < w+a))
  (h6 : ((b+(a+b+t0)+t1) ≤ t2))
  (h7 : (a ≤ t0)) : False := by
  omega


theorem d874 (a b g t0 t1 t2 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (g ≤ b))
  (h2 : ((b+(a+b+t0)+t1)+t2 < ((w+t0)+t1)+((g+a+t0))))
  (h3 : (b ≤ t2))
  (h4 : (w < b)) : False := by
  omega


theorem d877 (a b d g t0 t1 t2 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (0 < a))
  (h2 : (g < w+a))
  (h3 : (w < b))
  (h4 : ((a+b+t0) ≤ t1))
  (h5 : (a ≤ t0))
  (h6 : (3*((w+t0)+t1)+t2+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+t2) < 2*(b+(a+b+t0)+t1) ∨ 3*(((w+t0)+t1)+t2)+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)+((g+a+t0)))))
  (h7 : ((((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1)+t2)) < 2*((((w+t0)+t1)+t2)))) : False := by
  omega


theorem d879 (a b d g t0 t1 t2 w : Nat)
  (h0 : (g < w+a))
  (h1 : (w < b))
  (h2 : (b+t0 < w+g))
  (h3 : ((((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1)+t2)) < 2*((((w+t0)+t1)+t2))))
  (h4 : (3*((w+t0)+t1)+t2+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+t2) < 2*(b+(a+b+t0)+t1) ∨ 3*(((w+t0)+t1)+t2)+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)+((g+a+t0)))))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : (a ≤ t0))
  (h7 : (0 < a)) : False := by
  omega


theorem d881 (a b g t0 t1 t2 t3 w : Nat)
  (h0 : (w < b))
  (h1 : (g < w+a))
  (h2 : (a ≤ t0))
  (h3 : ((b+(b+(a+b+t0)+t1)+t2) ≤ t3))
  (h4 : ((a+b+t0) ≤ t1))
  (h5 : (0 < a))
  (h6 : (b+t0 < w+g))
  (h7 : (((b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+t2)+(((g+a+t0))))) : False := by
  omega


theorem d883 (a b d g t0 t1 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (b ≤ t2))
  (h2 : (3*(((w+t0)+t1)+t2)+(b+(b+(a+b+t0)+t1)+t2)+(((g+a+t0)))+2*(((d+t0)+t1)+t2) < 2*(((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1)+t2)) ∨ 3*((((w+t0)+t1)+t2)+(b+(b+(a+b+t0)+t1)+t2))+(((g+a+t0))) < 2*(b+(b+(a+b+t0)+t1)+t2)))
  (h3 : (0 < a))
  (h4 : (g < w+a))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : (a ≤ t0))
  (h7 : (b+t0 < w+g)) : False := by
  omega


theorem d885 (a b d g t0 t1 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (3*(((w+t0)+t1)+t2)+(b+(b+(a+b+t0)+t1)+t2)+(((g+a+t0)))+2*(((d+t0)+t1)+t2) < 2*(((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1)+t2)) ∨ 3*((((w+t0)+t1)+t2)+(b+(b+(a+b+t0)+t1)+t2))+(((g+a+t0))) < 2*(b+(b+(a+b+t0)+t1)+t2)))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (g < w+a))
  (h5 : (a ≤ t0))
  (h6 : (b+t0 < w+g))
  (h7 : (b ≤ t2)) : False := by
  omega


theorem d889 (a b d g t0 t1 w : Nat)
  (h0 : (g < w+a))
  (h1 : (3*((w+t0)+t1)+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+((g+a+t0)) < 2*(b+(a+b+t0)+t1)))
  (h2 : ((a+b+t0) ≤ t1))
  (h3 : (0 < a))
  (h4 : (a ≤ t0))
  (h5 : (b+t0 < w+g))
  (h6 : ((b+(b+(b+(b+(a+b+t0)+t1)))) < 2*(((((w+t0)+t1)+((g+a+t0))))))) : False := by
  omega


theorem d891 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : ((b+(b+(b+(b+(a+b+t0)+t1)))) < 2*(((((w+t0)+t1)+((g+a+t0)))))))
  (h2 : (a ≤ t0))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (g < w+a))
  (h5 : (b+t0 < w+g))
  (h6 : (3*((w+t0)+t1)+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+((g+a+t0)) < 2*(b+(a+b+t0)+t1))) : False := by
  omega


theorem d893 (a b g t0 t1 w : Nat)
  (h0 : (b+(((b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d895 (a b d g t0 t1 t4 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (3*((((w+t0)+t1)+((g+a+t0))))+t4+2*((((d+t0)+t1))) < 2*(b+(b+(b+(b+(a+b+t0)+t1)))) ∨ 3*(((((w+t0)+t1)+((g+a+t0))))+t4) < 2*(b+(b+(b+(a+b+t0)+t1))) ∨ 3*(((((w+t0)+t1)+((g+a+t0))))+t4)+2*((((d+t0)+t1))) < 2*(b+(b+(b+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))))))
  (h2 : ((a+b+t0) ≤ t1))
  (h3 : ((b+(b+(b+(a+b+t0)+t1))) ≤ t4))
  (h4 : (0 < a))
  (h5 : (b+t0 < w+g))
  (h6 : (g < w+a))
  (h7 : (w < b)) : False := by
  omega


theorem d897 (a b g t0 t1 w : Nat)
  (h0 : (b+(((b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d899 (a b d g t0 t1 w : Nat)
  (h0 : ((((b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0)))) ∨ b+(b+(b+(b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))+(((b+(a+b+t0)+t1)))))
  (h1 : (0 < a))
  (h2 : (g < w+a))
  (h3 : (b+t0 < w+g))
  (h4 : (3*((w+t0)+t1)+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+((g+a+t0)) < 2*(b+(a+b+t0)+t1)))
  (h5 : (a ≤ t0))
  (h6 : ((a+b+t0) ≤ t1))
  (h7 : ((g+a+t0) < (w+t0) ∨ b+(a+b+t0) < (w+t0)+(g+a+t0))) : False := by
  omega


theorem d901 (a b g t0 t1 w : Nat)
  (h0 : (b+(((b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d903 (a b g t0 t1 w : Nat)
  (h0 : (b+(((b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d905 (a b g t0 t1 w : Nat)
  (h0 : (w < b))
  (h1 : ((((b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))))
  (h2 : (g < w+a))
  (h3 : ((((((w+t0)+t1)+((g+a+t0))))+(((b+(a+b+t0)+t1)))+b) < (b+(b+(b+(b+(a+b+t0)+t1)))+b)))
  (h4 : ((a+b+t0) ≤ t1)) : False := by
  omega


theorem d907 (a b g t0 t1 w : Nat)
  (h0 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h1 : ((((b+(a+b+t0)+t1)))+b < ((((w+t0)+t1)+((g+a+t0)))))) : False := by
  omega


theorem d910 (a b g t0 t1 w : Nat)
  (h0 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h1 : ((((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0)))) ∨ ((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))+(((b+(a+b+t0)+t1))+b)))
  (h2 : (((((w+t0)+t1)+((g+a+t0)))) < (b+(b+(b+(a+b+t0)+t1))))) : False := by
  omega


theorem d912 (a b g t0 t1 w : Nat)
  (h0 : ((((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0)))) ∨ ((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))+(((b+(a+b+t0)+t1))+b)))
  (h1 : (((((w+t0)+t1)+((g+a+t0)))) < (b+(b+(b+(a+b+t0)+t1)))))
  (h2 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d914 (a b g t0 t1 w : Nat)
  (h0 : (g < w+a))
  (h1 : (((b+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0))))))
  (h2 : (b+t0 < w+g))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (a ≤ t0))
  (h5 : (w < b))
  (h6 : (0 < a)) : False := by
  omega


theorem d916 (a b g t0 t1 w : Nat)
  (h0 : (((((w+t0)+t1)+((g+a+t0)))) < (b+(b+(b+(a+b+t0)+t1)))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h2 : ((((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0)))) ∨ ((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))+(((b+(a+b+t0)+t1))+b))) : False := by
  omega


theorem d918 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (((b+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0))))))
  (h3 : (g < w+a))
  (h4 : ((a+b+t0) ≤ t1))
  (h5 : (w < b))
  (h6 : (b+t0 < w+g)) : False := by
  omega


theorem d920 (a b g t0 t1 w : Nat)
  (h0 : ((((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0)))) ∨ ((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))) < ((((w+t0)+t1)+((g+a+t0))))+(((b+(a+b+t0)+t1))+b)))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h2 : (((((w+t0)+t1)+((g+a+t0)))) < (b+(b+(b+(a+b+t0)+t1))))) : False := by
  omega


theorem d922 (a b g t0 t1 w : Nat)
  (h0 : ((a+b+t0) ≤ t1))
  (h1 : (b+t0 < w+g))
  (h2 : (0 < a))
  (h3 : (((b+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0))))))
  (h4 : (w < b))
  (h5 : (a ≤ t0))
  (h6 : (g < w+a)) : False := by
  omega


theorem d924 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (((b+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0))))))
  (h2 : (w < b))
  (h3 : (b+t0 < w+g))
  (h4 : (g < w+a))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : (a ≤ t0)) : False := by
  omega


theorem d926 (a b g t0 t1 w : Nat)
  (h0 : ((((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0))))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d928 (a b g t0 t1 w : Nat)
  (h0 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h1 : ((((b+(a+b+t0)+t1))+b) < ((((w+t0)+t1)+((g+a+t0)))))) : False := by
  omega


theorem d930 (a b g t0 t1 w : Nat)
  (h0 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h1 : (b+((b+(a+b+t0)+t1)) < (((w+t0)+t1)+((g+a+t0))))) : False := by
  omega


theorem d932 (a b d g t0 t1 t3 w : Nat)
  (h0 : (3*(((w+t0)+t1)+((g+a+t0)))+t3+2*(((d+t0)+t1)) < 2*(b+(b+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1)+((g+a+t0)))+t3) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((((w+t0)+t1)+((g+a+t0)))+t3)+2*(((d+t0)+t1)) < 2*(b+(b+(b+(a+b+t0)+t1))+((b+(a+b+t0)+t1)))))
  (h1 : (b+t0 < w+g))
  (h2 : ((b+(b+(a+b+t0)+t1)) ≤ t3))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (g < w+a))
  (h5 : (w < b))
  (h6 : (a ≤ t0))
  (h7 : (0 < a)) : False := by
  omega


theorem d934 (a b g t0 t1 w : Nat)
  (h0 : (b+((b+(a+b+t0)+t1)) < (((w+t0)+t1)+((g+a+t0)))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d937 (a b d g t0 t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (g < w+a))
  (h2 : ((b+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+((g+a+t0)))+((b+(a+b+t0)+t1))))
  (h3 : (a ≤ t0))
  (h4 : (3*((w+t0)+t1)+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+((g+a+t0)) < 2*(b+(a+b+t0)+t1)))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : (b+t0 < w+g))
  (h7 : ((((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))+t3)) < 2*(((((w+t0)+t1)+((g+a+t0)))+t3)))) : False := by
  omega


theorem d939 (a b d g t0 t1 t3 w : Nat)
  (h0 : (w < b))
  (h1 : (3*(((w+t0)+t1)+((g+a+t0)))+t3+2*(((d+t0)+t1)) < 2*(b+(b+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1)+((g+a+t0)))+t3) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((((w+t0)+t1)+((g+a+t0)))+t3)+2*(((d+t0)+t1)) < 2*(b+(b+(b+(a+b+t0)+t1))+((b+(a+b+t0)+t1)))))
  (h2 : (0 < a))
  (h3 : (g < w+a))
  (h4 : ((((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))+t3)) < 2*(((((w+t0)+t1)+((g+a+t0)))+t3))))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : (b+t0 < w+g))
  (h7 : (a ≤ t0))
  (h8 : (g ≤ b)) : False := by
  omega


theorem d941 (a b g t0 t1 t3 w : Nat)
  (h0 : (g < w+a))
  (h1 : (b+t0 < w+g))
  (h2 : (a ≤ t0))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (((b+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+b+t3) < ((((w+t0)+t1)+((g+a+t0)))+t3)))
  (h5 : (w < b))
  (h6 : (0 < a)) : False := by
  omega


theorem d943 (a b d g t0 t1 t3 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (b+t0 < w+g))
  (h2 : ((b+(b+(b+(a+b+t0)+t1))+t3) ≤ t4))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (w < b))
  (h5 : (g < w+a))
  (h6 : (a ≤ t0))
  (h7 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h8 : (3*((((w+t0)+t1)+((g+a+t0)))+t3)+t4+2*((((d+t0)+t1))+t3) < 2*(((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))+t3)) ∨ 3*(((((w+t0)+t1)+((g+a+t0)))+t3)+t4) < 2*(b+(b+(b+(a+b+t0)+t1))+t3) ∨ 3*(((((w+t0)+t1)+((g+a+t0)))+t3)+t4)+2*((((d+t0)+t1))+t3) < 2*(((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))+t3)+(((b+(a+b+t0)+t1))+b+t3))))
  (h9 : ((((b+(a+b+t0)+t1))+b+t3) < ((((w+t0)+t1)+((g+a+t0)))+t3) ∨ ((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))+t3) < ((((w+t0)+t1)+((g+a+t0)))+t3)+(((b+(a+b+t0)+t1))+b+t3))) : False := by
  omega


theorem d945 (a b g t0 t1 t3 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (w < b))
  (h2 : ((a+b+t0) ≤ t1))
  (h3 : (a ≤ t0))
  (h4 : (0 < a))
  (h5 : (((b+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+b+t3) < ((((w+t0)+t1)+((g+a+t0)))+t3)))
  (h6 : (g < w+a)) : False := by
  omega


theorem d947 (a b g t0 t1 t3 w : Nat)
  (h0 : (w < b))
  (h1 : ((a+b+t0) ≤ t1))
  (h2 : (g < w+a))
  (h3 : (0 < a))
  (h4 : (a ≤ t0))
  (h5 : (((b+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+b+t3) < ((((w+t0)+t1)+((g+a+t0)))+t3)))
  (h6 : (b+t0 < w+g)) : False := by
  omega


theorem d949 (a b g t0 t1 t3 w : Nat)
  (h0 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h1 : ((((b+(a+b+t0)+t1))+b+t3) < ((((w+t0)+t1)+((g+a+t0)))+t3))) : False := by
  omega


theorem d951 (a b g t0 t1 t3 w : Nat)
  (h0 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h1 : ((((b+(a+b+t0)+t1))+b+t3) < ((((w+t0)+t1)+((g+a+t0)))+t3))) : False := by
  omega


theorem d953 (a b g t0 t1 w : Nat)
  (h0 : (b+((b+(a+b+t0)+t1)) < (((w+t0)+t1)+((g+a+t0)))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d955 (a b g t0 t1 w : Nat)
  (h0 : (b+((b+(a+b+t0)+t1)) < (((w+t0)+t1)+((g+a+t0)))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d957 (a b g t0 t1 w : Nat)
  (h0 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1)+((g+a+t0)))))
  (h1 : (a ≤ t0))
  (h2 : (w < b))
  (h3 : (((((w+t0)+t1)+((g+a+t0)))+((b+(a+b+t0)+t1))+b) < (b+(b+(b+(a+b+t0)+t1))+b)))
  (h4 : ((a+b+t0) ≤ t1))
  (h5 : (b+t0 < w+g))
  (h6 : (g < w+a)) : False := by
  omega


theorem d959 (a b g t0 t1 w : Nat)
  (h0 : (((b+(a+b+t0)+t1))+b < (((w+t0)+t1)+((g+a+t0)))))
  (h1 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1)))) : False := by
  omega


theorem d961 (a b d g t0 t1 w : Nat)
  (h0 : ((a+b+t0) ≤ t1))
  (h1 : (w < b))
  (h2 : (g < w+a))
  (h3 : (3*((w+t0)+t1)+b+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+b)+((g+a+t0)) < 2*(b+(a+b+t0)+t1)))
  (h4 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+((g+a+t0))))
  (h5 : (a ≤ t0))
  (h6 : (b+t0 < w+g)) : False := by
  omega


theorem d963 (a b d g t0 t1 w : Nat)
  (h0 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+((g+a+t0))))
  (h1 : (g < w+a))
  (h2 : (b+t0 < w+g))
  (h3 : ((a+b+t0) ≤ t1))
  (h4 : (3*((w+t0)+t1)+b+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+b)+((g+a+t0)) < 2*(b+(a+b+t0)+t1)))
  (h5 : (a ≤ t0))
  (h6 : (w < b)) : False := by
  omega


end Five.Cuts.Elems
