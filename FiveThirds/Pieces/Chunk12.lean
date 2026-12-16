module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d1926 (a b d g t0 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (0 < a))
  (h2 : (a+g < w))
  (h3 : (a ≤ t0))
  (h4 : (b < (w+t0)+g))
  (h5 : ((b+(b+(a+b+t0)+(a+b+t0))) < (((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) : False := by
  omega


theorem d1928 (a b d g t0 w : Nat)
  (h0 : ((b+(b+(b+(a+b+t0)+(a+b+t0)))) < 2*((((w+t0)+g+(a+b+t0))))))
  (h1 : (a+g < w))
  (h2 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h3 : (a ≤ t0))
  (h4 : (0 < a)) : False := by
  omega


theorem d1930 (a b d g t0 w : Nat)
  (h0 : (a+g < w))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (b < (w+t0)+g))
  (h3 : ((b+(b+(a+b+t0)+(a+b+t0))) < (((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))
  (h4 : (a ≤ t0))
  (h5 : (0 < a)) : False := by
  omega


theorem d1932 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (3*(((w+t0)+g+(a+b+t0)))+t3+2*(((d+t0)+(a+b+t0))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3) < 2*(b+(b+(a+b+t0)+(a+b+t0))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3)+2*(((d+t0)+(a+b+t0))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))+(((a+b+t0))))))
  (h2 : ((b+(b+(a+b+t0)+(a+b+t0))) ≤ t3))
  (h3 : (a ≤ t0))
  (h4 : (a+g < w))
  (h5 : (b < (w+t0)+g))
  (h6 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0))) : False := by
  omega


theorem d1934 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : ((b+(b+(a+b+t0)+(a+b+t0))) < (((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))
  (h2 : (b < (w+t0)+g))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (a ≤ t0))
  (h5 : (a+g < w)) : False := by
  omega


theorem d1937 (a b d g t0 t3 w : Nat)
  (h0 : (3*(((w+t0)+g+(a+b+t0)))+t3+2*(((d+t0)+(a+b+t0))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3) < 2*(b+(b+(a+b+t0)+(a+b+t0))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3)+2*(((d+t0)+(a+b+t0))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))+(((a+b+t0))))))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (0 < a))
  (h3 : ((((b+(b+(a+b+t0)+(a+b+t0))))+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)) < 2*(((((w+t0)+g+(a+b+t0)))+t3))))
  (h4 : (a+g < w))
  (h5 : (b < (w+t0)+g))
  (h6 : (a ≤ t0)) : False := by
  omega


theorem d1939 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (b < (w+t0)+g))
  (h3 : ((((b+(b+(a+b+t0)+(a+b+t0))))+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)) < 2*(((((w+t0)+g+(a+b+t0)))+t3))))
  (h4 : (3*(((w+t0)+g+(a+b+t0)))+t3+2*(((d+t0)+(a+b+t0))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3) < 2*(b+(b+(a+b+t0)+(a+b+t0))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3)+2*(((d+t0)+(a+b+t0))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))+(((a+b+t0))))))
  (h5 : (a ≤ t0))
  (h6 : (a+g < w)) : False := by
  omega


theorem d1941 (a b d g t0 t3 t4 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (0 < a))
  (h2 : (((b+(b+(a+b+t0)+(a+b+t0))))+t4 < ((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))))))
  (h3 : (a+g < w))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : ((b+(b+(b+(a+b+t0)+(a+b+t0)))+t3) ≤ t4))
  (h6 : (b < (w+t0)+g)) : False := by
  omega


theorem d1943 (a b d g t0 t3 w : Nat)
  (h0 : (b < (w+t0)+g))
  (h1 : (0 < a))
  (h2 : (3*((((w+t0)+g+(a+b+t0)))+t3)+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)+((((a+b+t0))))+2*((((d+t0)+(a+b+t0)))+t3) < 2*(((b+(b+(a+b+t0)+(a+b+t0))))+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)) ∨ 3*(((((w+t0)+g+(a+b+t0)))+t3)+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+((((a+b+t0)))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))
  (h3 : (a ≤ t0))
  (h4 : (b ≤ t3)) : False := by
  omega


theorem d1945 (a b d g t0 t3 w : Nat)
  (h0 : (b ≤ t3))
  (h1 : (0 < a))
  (h2 : (b < (w+t0)+g))
  (h3 : (a ≤ t0))
  (h4 : (3*((((w+t0)+g+(a+b+t0)))+t3)+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)+((((a+b+t0))))+2*((((d+t0)+(a+b+t0)))+t3) < 2*(((b+(b+(a+b+t0)+(a+b+t0))))+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)) ∨ 3*(((((w+t0)+g+(a+b+t0)))+t3)+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+((((a+b+t0)))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3))) : False := by
  omega


theorem d1950 (a b d g t0 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (b < (w+t0)+g))
  (h2 : (a ≤ t0))
  (h3 : (a+g < w))
  (h4 : ((b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))) < 2*(((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))) : False := by
  omega


theorem d1952 (a b d g t0 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : ((b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))) < 2*(((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))))
  (h2 : (a+g < w))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (b < (w+t0)+g)) : False := by
  omega


theorem d1954 (a b g t0 w : Nat)
  (h0 : (b+((((b+(b+(a+b+t0)+(a+b+t0)))))) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d1956 (a b d g t0 t6 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))) ≤ t6))
  (h2 : (b < (w+t0)+g))
  (h3 : (3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6+2*((((((d+t0)+(a+b+t0)))))) < 2*(b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))) ∨ 3*(((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6) < 2*(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))) ∨ 3*(((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6)+2*((((((d+t0)+(a+b+t0)))))) < 2*(b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))))))
  (h4 : (a ≤ t0))
  (h5 : (a+g < w))
  (h6 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))) < 2*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))) : False := by
  omega


theorem d1958 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (b+((((b+(b+(a+b+t0)+(a+b+t0)))))) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))) : False := by
  omega


theorem d1961 (a b d g t0 t6 w : Nat)
  (h0 : (a+g < w))
  (h1 : (b ≤ t6))
  (h2 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (b < (w+t0)+g))
  (h5 : (a ≤ t0))
  (h6 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))))
  (h7 : ((((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6) ∨ ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))+(b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6)+(((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6))) : False := by
  omega


theorem d1963 (a b d g t0 t6 w : Nat)
  (h0 : (a+g < w))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h2 : (a ≤ t0))
  (h3 : (b < (w+t0)+g))
  (h4 : ((((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6) ∨ ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))+(b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6)+(((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6)))
  (h5 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))))
  (h6 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h7 : (b ≤ t6)) : False := by
  omega


theorem d1965 (a b d g t0 t6 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (a+g < w))
  (h2 : (a ≤ t0))
  (h3 : (((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6)))
  (h4 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))))
  (h5 : (b < (w+t0)+g))
  (h6 : (b ≤ t6)) : False := by
  omega


theorem d1967 (a b d g t0 t6 w : Nat)
  (h0 : (b ≤ t6))
  (h1 : (b < (w+t0)+g))
  (h2 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))))
  (h3 : (a ≤ t0))
  (h4 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h5 : (a+g < w))
  (h6 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h7 : ((((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6) ∨ ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))+(b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6)+(((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6))) : False := by
  omega


theorem d1969 (a b d g t0 t6 w : Nat)
  (h0 : (b ≤ t6))
  (h1 : (a+g < w))
  (h2 : (b < (w+t0)+g))
  (h3 : (a ≤ t0))
  (h4 : (((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6)))
  (h5 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))))
  (h6 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0))) : False := by
  omega


theorem d1971 (a b d g t0 t6 w : Nat)
  (h0 : (a+g < w))
  (h1 : (a ≤ t0))
  (h2 : (b < (w+t0)+g))
  (h3 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))))
  (h4 : (b ≤ t6))
  (h5 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h6 : (((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))+(((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6))) : False := by
  omega


theorem d1973 (a b g t0 t6 w : Nat)
  (h0 : ((((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6)))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d1975 (a b g t0 t6 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : ((((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6) < (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6))) : False := by
  omega


theorem d1977 (a b g t0 w : Nat)
  (h0 : (b+((((b+(b+(a+b+t0)+(a+b+t0)))))) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d1979 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (b+((((b+(b+(a+b+t0)+(a+b+t0)))))) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))) : False := by
  omega


theorem d1981 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (b < (w+t0)+g))
  (h2 : (a+g < w))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (((((b+(b+(a+b+t0)+(a+b+t0)))))) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h5 : (a ≤ t0)) : False := by
  omega


theorem d1983 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (((((b+(b+(a+b+t0)+(a+b+t0))))))+b < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))) : False := by
  omega


theorem d1986 (a b d g t0 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))))
  (h2 : (a+g < w))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (b < (w+t0)+g))
  (h5 : (0 < a)) : False := by
  omega


theorem d1988 (a b d g t0 w : Nat)
  (h0 : (b < (w+t0)+g))
  (h1 : (0 < a))
  (h2 : (a ≤ t0))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (a+g < w))
  (h5 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))) : False := by
  omega


theorem d1990 (a b d g t0 w : Nat)
  (h0 : (b < (w+t0)+g))
  (h1 : (a+g < w))
  (h2 : (a ≤ t0))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h5 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))) < 2*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))) : False := by
  omega


theorem d1992 (a b d g t0 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (0 < a))
  (h2 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h3 : (b < (w+t0)+g))
  (h4 : (a+g < w))
  (h5 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))) : False := by
  omega


theorem d1994 (a b d g t0 w : Nat)
  (h0 : (b < (w+t0)+g))
  (h1 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h2 : (a+g < w))
  (h3 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))) < 2*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h4 : (a ≤ t0))
  (h5 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0))) : False := by
  omega


theorem d1996 (a b d g t0 w : Nat)
  (h0 : (a+g < w))
  (h1 : (b < (w+t0)+g))
  (h2 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (a ≤ t0))
  (h5 : (0 < a)) : False := by
  omega


theorem d1998 (a b d g t0 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (a+g < w))
  (h2 : (a ≤ t0))
  (h3 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))) < 2*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h4 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h5 : (b < (w+t0)+g)) : False := by
  omega


theorem d2000 (a b d g t0 w : Nat)
  (h0 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))) < 2*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h1 : (b < (w+t0)+g))
  (h2 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h3 : (a+g < w))
  (h4 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))))
  (h5 : (a ≤ t0)) : False := by
  omega


theorem d2002 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))) : False := by
  omega


theorem d2004 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+b) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))) : False := by
  omega


theorem d2006 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (b+(((b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))) : False := by
  omega


theorem d2008 (a b d g t0 t5 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (b < (w+t0)+g))
  (h2 : (0 < a))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5+2*(((((d+t0)+(a+b+t0))))) < 2*(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))) ∨ 3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5) < 2*(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) ∨ 3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5)+2*(((((d+t0)+(a+b+t0))))) < 2*(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))))))
  (h5 : ((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) ≤ t5))
  (h6 : (a+g < w)) : False := by
  omega


theorem d2010 (a b g t0 w : Nat)
  (h0 : (b+(((b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2013 (a b d g t0 t5 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : ((b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+t5 < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0)))))))
  (h3 : (b < (w+t0)+g))
  (h4 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h5 : (0 < a))
  (h6 : (a+g < w))
  (h7 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5) ∨ ((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5)+((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5))) : False := by
  omega


theorem d2015 (a b d g t0 t5 w : Nat)
  (h0 : ((b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+t5 < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0)))))))
  (h1 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5) ∨ ((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5)+((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5)))
  (h2 : (b < (w+t0)+g))
  (h3 : (a+g < w))
  (h4 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h5 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h6 : (0 < a))
  (h7 : (a ≤ t0)) : False := by
  omega


theorem d2017 (a b d g t0 t5 w : Nat)
  (h0 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5)))
  (h1 : (a+g < w))
  (h2 : (b < (w+t0)+g))
  (h3 : (0 < a))
  (h4 : (a ≤ t0))
  (h5 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0))) : False := by
  omega


theorem d2019 (a b d g t0 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (a+g < w))
  (h2 : (a ≤ t0))
  (h3 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h4 : ((b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+t5 < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0)))))))
  (h5 : (b < (w+t0)+g))
  (h6 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h7 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5) ∨ ((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5)+((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5))) : False := by
  omega


theorem d2021 (a b d g t0 t5 w : Nat)
  (h0 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5)))
  (h1 : (a+g < w))
  (h2 : (0 < a))
  (h3 : (a ≤ t0))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (b < (w+t0)+g)) : False := by
  omega


theorem d2023 (a b d g t0 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (a ≤ t0))
  (h3 : (a+g < w))
  (h4 : (((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5)))
  (h5 : (b < (w+t0)+g)) : False := by
  omega


theorem d2025 (a b g t0 t5 w : Nat)
  (h0 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5)))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2027 (a b g t0 t5 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5) < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5))) : False := by
  omega


theorem d2029 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (b+(((b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))) : False := by
  omega


theorem d2031 (a b g t0 w : Nat)
  (h0 : (b+(((b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2033 (a b d g t0 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (0 < a))
  (h2 : (b < (w+t0)+g))
  (h3 : (a ≤ t0))
  (h4 : ((((b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))
  (h5 : (a+g < w)) : False := by
  omega


theorem d2035 (a b g t0 w : Nat)
  (h0 : ((((b+(b+(a+b+t0)+(a+b+t0)))))+b < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2038 (a b g t0 w : Nat)
  (h0 : ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) < (b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h2 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) ∨ ((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b))) : False := by
  omega


theorem d2040 (a b g t0 w : Nat)
  (h0 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) ∨ ((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b)))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h2 : ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) < (b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))) : False := by
  omega


theorem d2042 (a b d g t0 w : Nat)
  (h0 : (a+g < w))
  (h1 : (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))
  (h2 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h3 : (0 < a))
  (h4 : (b < (w+t0)+g))
  (h5 : (a ≤ t0)) : False := by
  omega


theorem d2044 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) < (b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))))
  (h2 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) ∨ ((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b))) : False := by
  omega


theorem d2046 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a+g < w))
  (h2 : (a ≤ t0))
  (h3 : (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))
  (h4 : (b < (w+t0)+g))
  (h5 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0))) : False := by
  omega


theorem d2048 (a b g t0 w : Nat)
  (h0 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) ∨ ((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b)))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h2 : ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))) < (b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))) : False := by
  omega


theorem d2050 (a b d g t0 w : Nat)
  (h0 : (b < (w+t0)+g))
  (h1 : (0 < a))
  (h2 : (a ≤ t0))
  (h3 : (a+g < w))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))) : False := by
  omega


theorem d2052 (a b d g t0 w : Nat)
  (h0 : (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (0 < a))
  (h4 : (b < (w+t0)+g))
  (h5 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0))) : False := by
  omega


theorem d2054 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))) : False := by
  omega


theorem d2056 (a b g t0 w : Nat)
  (h0 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2058 (a b g t0 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : (b+((b+(b+(a+b+t0)+(a+b+t0)))) < ((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))) : False := by
  omega


theorem d2060 (a b d g t0 t4 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (b < (w+t0)+g))
  (h2 : ((b+(b+(b+(a+b+t0)+(a+b+t0)))) ≤ t4))
  (h3 : (a ≤ t0))
  (h4 : (a+g < w))
  (h5 : (3*((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4+2*((((d+t0)+(a+b+t0)))) < 2*(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) ∨ 3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))) ∨ 3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)+2*((((d+t0)+(a+b+t0)))) < 2*(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0)))))))
  (h6 : (0 < a)) : False := by
  omega


theorem d2062 (a b g t0 w : Nat)
  (h0 : (b+((b+(b+(a+b+t0)+(a+b+t0)))) < ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2065 (a b d g t0 t4 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (a ≤ t0))
  (h2 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h3 : ((b+(b+(b+(a+b+t0)+(a+b+t0))))+t4 < ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0))))))
  (h4 : (a+g < w))
  (h5 : (b < (w+t0)+g))
  (h6 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4) ∨ ((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)+(((b+(b+(a+b+t0)+(a+b+t0))))+b+t4)))
  (h7 : ((((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4)) < 2*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)))) : False := by
  omega


theorem d2067 (a b d g t0 t4 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : ((b+(b+(b+(a+b+t0)+(a+b+t0))))+t4 < ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0))))))
  (h2 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4) ∨ ((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)+(((b+(b+(a+b+t0)+(a+b+t0))))+b+t4)))
  (h3 : (a+g < w))
  (h4 : ((((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4)) < 2*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4))))
  (h5 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h6 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h7 : (b < (w+t0)+g)) : False := by
  omega


theorem d2069 (a b d g t0 t4 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (0 < a))
  (h2 : (b < (w+t0)+g))
  (h3 : (a ≤ t0))
  (h4 : (a+g < w))
  (h5 : (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4))) : False := by
  omega


theorem d2071 (a b d g t0 t4 t5 w : Nat)
  (h0 : (a+g < w))
  (h1 : (b < (w+t0)+g))
  (h2 : (a ≤ t0))
  (h3 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h4 : (3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)+t5+2*(((((d+t0)+(a+b+t0))))+t4) < 2*(((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4)) ∨ 3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)+t5) < 2*(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4) ∨ 3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)+t5)+2*(((((d+t0)+(a+b+t0))))+t4) < 2*(((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4)+(((b+(b+(a+b+t0)+(a+b+t0))))+b+t4))))
  (h5 : ((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4) ≤ t5))
  (h6 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h7 : ((b+(b+(b+(a+b+t0)+(a+b+t0))))+t4 < ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0))))))
  (h8 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4) ∨ ((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)+(((b+(b+(a+b+t0)+(a+b+t0))))+b+t4))) : False := by
  omega


theorem d2073 (a b d g t0 t4 w : Nat)
  (h0 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h1 : (a+g < w))
  (h2 : (a ≤ t0))
  (h3 : (0 < a))
  (h4 : (b < (w+t0)+g))
  (h5 : (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4))) : False := by
  omega


theorem d2075 (a b d g t0 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h2 : (b < (w+t0)+g))
  (h3 : (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+b+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)))
  (h4 : (a ≤ t0))
  (h5 : (a+g < w)) : False := by
  omega


theorem d2077 (a b g t0 t4 w : Nat)
  (h0 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h1 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4))) : False := by
  omega


theorem d2079 (a b g t0 t4 w : Nat)
  (h0 : ((((b+(b+(a+b+t0)+(a+b+t0))))+b+t4) < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2081 (a b g t0 w : Nat)
  (h0 : (b+((b+(b+(a+b+t0)+(a+b+t0)))) < ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))
  (h1 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2083 (a b d g t0 w : Nat)
  (h0 : (3*((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0))))+2*((((d+t0)+(a+b+t0)))) < 2*(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) ∨ 3*((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2085 (a b d g t0 w : Nat)
  (h0 : (3*((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+b+((b+(b+(a+b+t0)+(a+b+t0))))+2*((((d+t0)+(a+b+t0)))) < 2*(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) ∨ 3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+b)+((b+(b+(a+b+t0)+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


theorem d2087 (a b d g t0 w : Nat)
  (h0 : (3*((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+b+((b+(b+(a+b+t0)+(a+b+t0))))+2*((((d+t0)+(a+b+t0)))) < 2*(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))) ∨ 3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+b)+((b+(b+(a+b+t0)+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))))) : False := by
  omega


end Five.Cuts.Elems
