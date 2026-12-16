module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d2414 (a b f2 g t2 t8 w : Nat)
  (h0 : (f2 ≤ a+t2))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))+b+t8) < (((((((((w+g+a))+t2))+f2))))+t8)))
  (h5 : (b < w+g)) : False := by
  omega


theorem d2416 (a b f2 g t2 t8 w : Nat)
  (h0 : (((((((b+(b+(b+(a+b+a))+t2))))))+b+t8) < (((((((((w+g+a))+t2))+f2))))+t8)))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2418 (a b f2 g t2 t8 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (((((((b+(b+(b+(a+b+a))+t2))))))+b+t8) < (((((((((w+g+a))+t2))+f2))))+t8))) : False := by
  omega


theorem d2420 (a b f2 g t2 w : Nat)
  (h0 : (b+(((((b+(b+(b+(a+b+a))+t2)))))) < ((((((((w+g+a))+t2))+f2))))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2422 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+(((((b+(b+(b+(a+b+a))+t2)))))) < ((((((((w+g+a))+t2))+f2)))))) : False := by
  omega


theorem d2424 (a b f2 g t2 w : Nat)
  (h0 : ((b+(a+b+a)) ≤ t2))
  (h1 : (a+(b+(a+b+a)) ≤ f2))
  (h2 : ((((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2))))))+b) < (b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+b)))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (b < w+g)) : False := by
  omega


theorem d2426 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : ((((((b+(b+(b+(a+b+a))+t2))))))+b < ((((((((w+g+a))+t2))+f2)))))) : False := by
  omega


theorem d2429 (a b f2 g t2 w : Nat)
  (h0 : ((((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2)))) ∨ ((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) < ((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2)))))+b)))
  (h1 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h2 : (g < w))
  (h3 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h4 : (w < b))
  (h5 : (a < b))
  (h6 : (b < w+g)) : False := by
  omega


theorem d2431 (a b f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : ((((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2)))) ∨ ((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) < ((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2)))))+b)))
  (h4 : (g < w))
  (h5 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h6 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2433 (a b f2 g t2 w : Nat)
  (h0 : (g < w))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (f2 ≤ a+t2))
  (h3 : (w < b))
  (h4 : (b < w+g))
  (h5 : (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2)))))) : False := by
  omega


theorem d2435 (a b f2 g t2 w : Nat)
  (h0 : ((((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2)))) ∨ ((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) < ((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2)))))+b)))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h2 : (g < w))
  (h3 : (w < b))
  (h4 : (b < w+g))
  (h5 : (a < b))
  (h6 : (b+f2 < ((w+g+a))+(b+(a+b+a)))) : False := by
  omega


theorem d2437 (a b f2 g t2 w : Nat)
  (h0 : (g < w))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2))))))
  (h3 : (w < b))
  (h4 : (b < w+g))
  (h5 : (f2 ≤ a+t2)) : False := by
  omega


theorem d2439 (a b f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : ((((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2)))) ∨ ((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) < ((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2)))))+b)))
  (h4 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h5 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h6 : (a < b)) : False := by
  omega


theorem d2441 (a b f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (g < w))
  (h2 : (f2 ≤ a+t2))
  (h3 : (b < w+g))
  (h4 : (w < b))
  (h5 : (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2)))))) : False := by
  omega


theorem d2443 (a b f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (g < w))
  (h2 : (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2))))))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (f2 ≤ a+t2))
  (h5 : (w < b)) : False := by
  omega


theorem d2445 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : ((((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2)))))) : False := by
  omega


theorem d2447 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : ((((((b+(b+(b+(a+b+a))+t2)))))+b) < ((((((((w+g+a))+t2))+f2)))))) : False := by
  omega


theorem d2449 (a b f2 g t2 w : Nat)
  (h0 : (b+((((b+(b+(b+(a+b+a))+t2))))) < (((((((w+g+a))+t2))+f2)))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2451 (a b d f2 g t2 t7 w : Nat)
  (h0 : ((b+(a+b+a)) ≤ t2))
  (h1 : (b < w+g))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : ((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) ≤ t7))
  (h4 : (3*(((((((w+g+a))+t2))+f2)))+t7+2*(((((((d+a))+t2))))) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) ∨ 3*((((((((w+g+a))+t2))+f2)))+t7) < 2*(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*((((((((w+g+a))+t2))+f2)))+t7)+2*(((((((d+a))+t2))))) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))))))
  (h5 : (w < b))
  (h6 : (a+(b+(a+b+a)) ≤ f2))
  (h7 : (g < w)) : False := by
  omega


theorem d2453 (a b f2 g t2 w : Nat)
  (h0 : (b+((((b+(b+(b+(a+b+a))+t2))))) < (((((((w+g+a))+t2))+f2)))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2456 (a b d f2 g t2 t7 w : Nat)
  (h0 : (g < w))
  (h1 : ((b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7 < (((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2)))))))
  (h2 : (a+(b+(a+b+a)) ≤ f2))
  (h3 : (a < b))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : (b < w+g))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h8 : ((w+g+a) < (a+b+a)))
  (h9 : ((((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7)) < 2*(((((((((w+g+a))+t2))+f2)))+t7)))) : False := by
  omega


theorem d2458 (a b d f2 g t2 t7 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (g < w))
  (h2 : (a+(b+(a+b+a)) ≤ f2))
  (h3 : (b < w+g))
  (h4 : ((((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7)) < 2*(((((((((w+g+a))+t2))+f2)))+t7))))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h7 : ((b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7 < (((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2)))))))
  (h8 : (a < b))
  (h9 : ((b+(a+b+a)) ≤ t2)) : False := by
  omega


theorem d2460 (a b f2 g t2 t7 w : Nat)
  (h0 : (f2 ≤ a+t2))
  (h1 : (b < w+g))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : (g < w))
  (h4 : (w < b))
  (h5 : (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))+b+t7) < ((((((((w+g+a))+t2))+f2)))+t7))) : False := by
  omega


theorem d2462 (a b d f2 g t2 t7 t8 w : Nat)
  (h0 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7) ≤ t8))
  (h5 : (a < b))
  (h6 : (g < w))
  (h7 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h8 : (b < w+g))
  (h9 : (3*((((((((w+g+a))+t2))+f2)))+t7)+t8+2*((((((((d+a))+t2)))))+t7) < 2*(((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7)) ∨ 3*(((((((((w+g+a))+t2))+f2)))+t7)+t8) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7) ∨ 3*(((((((((w+g+a))+t2))+f2)))+t7)+t8)+2*((((((((d+a))+t2)))))+t7) < 2*(((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7)+(((((b+(b+(b+(a+b+a))+t2)))))+b+t7))))
  (h10 : ((((((b+(b+(b+(a+b+a))+t2)))))+b+t7) < ((((((((w+g+a))+t2))+f2)))+t7) ∨ ((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7) < ((((((((w+g+a))+t2))+f2)))+t7)+(((((b+(b+(b+(a+b+a))+t2)))))+b+t7))) : False := by
  omega


theorem d2464 (a b f2 g t2 t7 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (g < w))
  (h2 : (b < w+g))
  (h3 : (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))+b+t7) < ((((((((w+g+a))+t2))+f2)))+t7)))
  (h4 : (f2 ≤ a+t2))
  (h5 : (w < b)) : False := by
  omega


theorem d2466 (a b f2 g t2 t7 w : Nat)
  (h0 : (b < w+g))
  (h1 : (f2 ≤ a+t2))
  (h2 : (w < b))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (g < w))
  (h5 : (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))+b+t7) < ((((((((w+g+a))+t2))+f2)))+t7))) : False := by
  omega


theorem d2468 (a b f2 g t2 t7 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : ((((((b+(b+(b+(a+b+a))+t2)))))+b+t7) < ((((((((w+g+a))+t2))+f2)))+t7))) : False := by
  omega


theorem d2470 (a b f2 g t2 t7 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : ((((((b+(b+(b+(a+b+a))+t2)))))+b+t7) < ((((((((w+g+a))+t2))+f2)))+t7))) : False := by
  omega


theorem d2472 (a b f2 g t2 w : Nat)
  (h0 : (b+((((b+(b+(b+(a+b+a))+t2))))) < (((((((w+g+a))+t2))+f2)))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2474 (a b f2 g t2 w : Nat)
  (h0 : (b+((((b+(b+(b+(a+b+a))+t2))))) < (((((((w+g+a))+t2))+f2)))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2476 (a b f2 g t2 w : Nat)
  (h0 : (a+(b+(a+b+a)) ≤ f2))
  (h1 : (b < w+g))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (g < w))
  (h4 : (((((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2)))))+b) < (b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+b)))
  (h5 : (w < b))
  (h6 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d2478 (a b f2 g t2 w : Nat)
  (h0 : (((((b+(b+(b+(a+b+a))+t2)))))+b < (((((((w+g+a))+t2))+f2)))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2481 (a b f2 g t2 w : Nat)
  (h0 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h2 : (a < b))
  (h3 : (((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2))) ∨ ((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) < (((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2))))+b)))
  (h4 : (b < w+g))
  (h5 : (w < b))
  (h6 : (g < w)) : False := by
  omega


theorem d2483 (a b f2 g t2 w : Nat)
  (h0 : (((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2))) ∨ ((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) < (((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2))))+b)))
  (h1 : (g < w))
  (h2 : (a < b))
  (h3 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h4 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h5 : (w < b))
  (h6 : (b < w+g)) : False := by
  omega


theorem d2485 (a b f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (b < w+g))
  (h2 : (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2)))))
  (h3 : (g < w))
  (h4 : (w < b))
  (h5 : (f2 ≤ a+t2)) : False := by
  omega


theorem d2487 (a b f2 g t2 w : Nat)
  (h0 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h1 : (((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2))) ∨ ((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) < (((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2))))+b)))
  (h2 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h3 : (b < w+g))
  (h4 : (a < b))
  (h5 : (w < b))
  (h6 : (g < w)) : False := by
  omega


theorem d2489 (a b f2 g t2 w : Nat)
  (h0 : (f2 ≤ a+t2))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2))))) : False := by
  omega


theorem d2491 (a b f2 g t2 w : Nat)
  (h0 : (a < b))
  (h1 : (((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2))) ∨ ((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) < (((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2))))+b)))
  (h2 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h3 : (g < w))
  (h4 : (b < w+g))
  (h5 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h6 : (w < b)) : False := by
  omega


theorem d2493 (a b f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (f2 ≤ a+t2))
  (h2 : (b < w+g))
  (h3 : (w < b))
  (h4 : (g < w))
  (h5 : (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2))))) : False := by
  omega


theorem d2495 (a b f2 g t2 w : Nat)
  (h0 : (g < w))
  (h1 : (f2 ≤ a+t2))
  (h2 : (0 < a))
  (h3 : (b < w+g))
  (h4 : (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2)))))
  (h5 : (w < b)) : False := by
  omega


theorem d2497 (a b f2 g t2 w : Nat)
  (h0 : (((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2)))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2499 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (((((b+(b+(b+(a+b+a))+t2))))+b) < (((((((w+g+a))+t2))+f2))))) : False := by
  omega


theorem d2501 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+(((b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2)))) : False := by
  omega


theorem d2503 (a b d f2 g t2 t6 w : Nat)
  (h0 : (w < b))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(b+(b+(b+(b+(a+b+a))+t2)))) ≤ t6))
  (h3 : (b < w+g))
  (h4 : ((b+(a+b+a)) ≤ t2))
  (h5 : (g < w))
  (h6 : (a+(b+(a+b+a)) ≤ f2))
  (h7 : (3*((((((w+g+a))+t2))+f2))+t6+2*((((((d+a))+t2)))) < 2*(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2))+t6) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*(((((((w+g+a))+t2))+f2))+t6)+2*((((((d+a))+t2)))) < 2*(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))))) : False := by
  omega


theorem d2505 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+(((b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2)))) : False := by
  omega


theorem d2508 (a b d f2 g t2 t6 w : Nat)
  (h0 : (g < w))
  (h1 : ((b+(b+(b+(b+(b+(a+b+a))+t2))))+t6 < ((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2))))))
  (h2 : (b < w+g))
  (h3 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (a+(b+(a+b+a)) ≤ f2))
  (h7 : (w < b))
  (h8 : ((w+g+a) < (a+b+a)))
  (h9 : ((((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+t6)) < 2*((((((((w+g+a))+t2))+f2))+t6)))) : False := by
  omega


theorem d2510 (a b d f2 g t2 t6 w : Nat)
  (h0 : ((b+(b+(b+(b+(b+(a+b+a))+t2))))+t6 < ((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2))))))
  (h1 : (w < b))
  (h2 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h3 : (b < w+g))
  (h4 : ((b+(a+b+a)) ≤ t2))
  (h5 : ((((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+t6)) < 2*((((((((w+g+a))+t2))+f2))+t6))))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h8 : (a+(b+(a+b+a)) ≤ f2))
  (h9 : (g < w)) : False := by
  omega


theorem d2512 (a b f2 g t2 t6 w : Nat)
  (h0 : (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+b+t6) < (((((((w+g+a))+t2))+f2))+t6)))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : (f2 ≤ a+t2))
  (h4 : (b < w+g))
  (h5 : ((w+g+a) < (a+b+a))) : False := by
  omega


theorem d2514 (a b d f2 g t2 t6 w : Nat)
  (h0 : (3*((((((w+g+a))+t2))+f2))+t6+2*((((((d+a))+t2)))) < 2*(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2))+t6) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*(((((((w+g+a))+t2))+f2))+t6)+2*((((((d+a))+t2)))) < 2*(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))))))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : (a+(b+(a+b+a)) ≤ f2))
  (h3 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h4 : (w < b))
  (h5 : (g < w))
  (h6 : (b < w+g))
  (h7 : ((w+g+a) < (a+b+a)))
  (h8 : (((((b+(b+(b+(a+b+a))+t2))))+b+t6) < (((((((w+g+a))+t2))+f2))+t6) ∨ ((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+t6) < (((((((w+g+a))+t2))+f2))+t6)+((((b+(b+(b+(a+b+a))+t2))))+b+t6))) : False := by
  omega


theorem d2516 (a b f2 g t2 t6 w : Nat)
  (h0 : (w < b))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (f2 ≤ a+t2))
  (h3 : (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+b+t6) < (((((((w+g+a))+t2))+f2))+t6)))
  (h4 : (b < w+g))
  (h5 : (g < w)) : False := by
  omega


theorem d2518 (a b f2 g t2 t6 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (0 < a))
  (h4 : (f2 ≤ a+t2))
  (h5 : (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+b+t6) < (((((((w+g+a))+t2))+f2))+t6))) : False := by
  omega


theorem d2520 (a b f2 g t2 t6 w : Nat)
  (h0 : (((((b+(b+(b+(a+b+a))+t2))))+b+t6) < (((((((w+g+a))+t2))+f2))+t6)))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2522 (a b f2 g t2 t6 w : Nat)
  (h0 : (((((b+(b+(b+(a+b+a))+t2))))+b+t6) < (((((((w+g+a))+t2))+f2))+t6)))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2524 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+(((b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2)))) : False := by
  omega


theorem d2526 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+(((b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2)))) : False := by
  omega


theorem d2528 (a b f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : ((((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2))))+b) < (b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+b)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (b < w+g))
  (h4 : (a+(b+(a+b+a)) ≤ f2))
  (h5 : (g < w))
  (h6 : (w < b)) : False := by
  omega


theorem d2530 (a b f2 g t2 w : Nat)
  (h0 : ((((b+(b+(b+(a+b+a))+t2))))+b < ((((((w+g+a))+t2))+f2))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2533 (a b f2 g t2 w : Nat)
  (h0 : (((((((w+g+a))+t2))+f2)) < (b+(b+(b+(b+(b+(a+b+a))+t2))))))
  (h1 : ((((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2)) ∨ ((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2)))+b)))
  (h2 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2535 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (((((((w+g+a))+t2))+f2)) < (b+(b+(b+(b+(b+(a+b+a))+t2))))))
  (h2 : ((((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2)) ∨ ((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2)))+b))) : False := by
  omega


theorem d2537 (a b f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : (((b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2))))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (f2 ≤ a+t2)) : False := by
  omega


theorem d2539 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (((((((w+g+a))+t2))+f2)) < (b+(b+(b+(b+(b+(a+b+a))+t2))))))
  (h2 : ((((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2)) ∨ ((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2)))+b))) : False := by
  omega


theorem d2541 (a b f2 g t2 w : Nat)
  (h0 : (((b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2))))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (b < w+g))
  (h3 : (f2 ≤ a+t2))
  (h4 : (w < b))
  (h5 : (g < w)) : False := by
  omega


theorem d2543 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : ((((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2)) ∨ ((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))) < ((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2)))+b)))
  (h2 : (((((((w+g+a))+t2))+f2)) < (b+(b+(b+(b+(b+(a+b+a))+t2)))))) : False := by
  omega


theorem d2545 (a b f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (g < w))
  (h3 : (((b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2))))
  (h4 : (w < b))
  (h5 : (f2 ≤ a+t2)) : False := by
  omega


theorem d2547 (a b f2 g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (f2 ≤ a+t2))
  (h2 : (((b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2))))
  (h3 : (w < b))
  (h4 : (g < w))
  (h5 : (b < w+g)) : False := by
  omega


theorem d2549 (a b f2 g t2 w : Nat)
  (h0 : ((((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2551 (a b f2 g t2 w : Nat)
  (h0 : ((((b+(b+(b+(a+b+a))+t2)))+b) < ((((((w+g+a))+t2))+f2))))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2553 (a b f2 g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h1 : (b+((b+(b+(b+(a+b+a))+t2))) < (((((w+g+a))+t2))+f2))) : False := by
  omega


theorem d2555 (a b d f2 g t2 t5 w : Nat)
  (h0 : (w < b))
  (h1 : (a+(b+(a+b+a)) ≤ f2))
  (h2 : (b < w+g))
  (h3 : ((b+(a+b+a)) ≤ t2))
  (h4 : ((b+(b+(b+(b+(a+b+a))+t2))) ≤ t5))
  (h5 : (g < w))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : (3*(((((w+g+a))+t2))+f2)+t5+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2))+f2)+t5) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2))+f2)+t5)+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2)))))) : False := by
  omega


theorem d2557 (a b f2 g t2 w : Nat)
  (h0 : (b+((b+(b+(b+(a+b+a))+t2))) < (((((w+g+a))+t2))+f2)))
  (h1 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2))))) : False := by
  omega


theorem d2560 (a b d f2 g t2 t5 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : (b < w+g))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h6 : (w < b))
  (h7 : (3*(((((w+g+a))+t2))+f2)+t5+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2))+f2)+t5) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2))+f2)+t5)+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2))))))
  (h8 : (g < w))
  (h9 : ((((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))+t5)) < 2*(((((((w+g+a))+t2))+f2)+t5)))) : False := by
  omega


theorem d2562 (a b d f2 g t2 t5 w : Nat)
  (h0 : ((((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))+t5)) < 2*(((((((w+g+a))+t2))+f2)+t5))))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (g < w))
  (h3 : (w < b))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (a+(b+(a+b+a)) ≤ f2))
  (h7 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h8 : (3*(((((w+g+a))+t2))+f2)+t5+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2))+f2)+t5) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2))+f2)+t5)+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2))))))
  (h9 : (b < w+g)) : False := by
  omega


theorem d2564 (a b f2 g t2 t5 w : Nat)
  (h0 : (w < b))
  (h1 : (((b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+b+t5) < ((((((w+g+a))+t2))+f2)+t5)))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : (f2 ≤ a+t2))
  (h4 : (g < w))
  (h5 : (b < w+g)) : False := by
  omega


theorem d2566 (a b d f2 g t2 t5 w : Nat)
  (h0 : (3*(((((w+g+a))+t2))+f2)+t5+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2))+f2)+t5) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2))+f2)+t5)+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2))))))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : (a+(b+(a+b+a)) ≤ f2))
  (h3 : (g < w))
  (h4 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : (w < b))
  (h7 : (b < w+g))
  (h8 : ((((b+(b+(b+(a+b+a))+t2)))+b+t5) < ((((((w+g+a))+t2))+f2)+t5) ∨ ((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))+t5) < ((((((w+g+a))+t2))+f2)+t5)+(((b+(b+(b+(a+b+a))+t2)))+b+t5))) : False := by
  omega


theorem d2568 (a b f2 g t2 t5 w : Nat)
  (h0 : (g < w))
  (h1 : (((b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+b+t5) < ((((((w+g+a))+t2))+f2)+t5)))
  (h2 : (w < b))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (f2 ≤ a+t2))
  (h5 : (b < w+g)) : False := by
  omega


theorem d2570 (a b f2 g t2 t5 w : Nat)
  (h0 : (f2 ≤ a+t2))
  (h1 : (((b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+b+t5) < ((((((w+g+a))+t2))+f2)+t5)))
  (h2 : (w < b))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (b < w+g)) : False := by
  omega


end Five.Cuts.Elems
