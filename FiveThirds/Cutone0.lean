module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
private theorem validOf {n : Nat} {m : Mode} {x : State} (t : Walk n m x) : Valid x := by
  cases n with
  | zero => exact t
  | succ n => exact t.1
private theorem d3 (a b g t0 w : Nat)
  (h0 : (b+g < w+a))
  (h1 : (w < b))
  (h2 : ((a+b+t0) < (w+t0)+g)) : False := by
  omega

private theorem d6 (a b d g t0 t1 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b+g < w+a))
  (h3 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+g)))
  (h4 : (a ≤ t0))
  (h5 : (0 < g))
  (h6 : ((((a+b+t0))+(b+(a+b+t0)+t1)) < 2*(((w+t0)+t1)))) : False := by
  omega

private theorem d8 (a b d g t0 t1 w : Nat)
  (h0 : ((((a+b+t0))+(b+(a+b+t0)+t1)) < 2*(((w+t0)+t1))))
  (h1 : (0 < g))
  (h2 : (a ≤ t0))
  (h3 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+g)))
  (h4 : (a < b))
  (h5 : (b+g < w+a))
  (h6 : (w < b)) : False := by
  omega

private theorem d10 (a b g t0 t1 t2 w : Nat)
  (h0 : (b+g < w+a))
  (h1 : ((b+(a+b+t0)+t1) ≤ t2))
  (h2 : (w < b))
  (h3 : (0 < g))
  (h4 : (a < b))
  (h5 : (a ≤ t0))
  (h6 : (((a+b+t0))+t2 < ((w+t0)+t1)+g)) : False := by
  omega

private theorem d12 (a b d g t0 t1 w : Nat)
  (h0 : (3*((w+t0)+t1)+(b+(a+b+t0)+t1)+g+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+(b+(a+b+t0)+t1))+g < 2*(b+(a+b+t0)+t1)))
  (h1 : (a < b))
  (h2 : (b < 2*w))
  (h3 : (b+g < w+a))
  (h4 : (0 < g))
  (h5 : (a ≤ t0))
  (h6 : (b ≤ t1)) : False := by
  omega

private theorem d14 (a b d g t0 t1 w : Nat)
  (h0 : (0 < g))
  (h1 : (3*((w+t0)+t1)+(b+(a+b+t0)+t1)+g+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+(b+(a+b+t0)+t1))+g < 2*(b+(a+b+t0)+t1)))
  (h2 : (b ≤ t1))
  (h3 : (b < 2*w))
  (h4 : (a < b))
  (h5 : (b+g < w+a))
  (h6 : (a ≤ t0)) : False := by
  omega

private theorem d4 (a b d g t0 t1 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < 2*w))
  (h3 : (a ≤ t0))
  (h4 : (b+g < w+a))
  (h5 : (b ≤ t1))
  (h6 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+g)))
  (tree : Walk 3 .oneLL ⟨((a+b+t0)), (b+(a+b+t0)+t1), ((d+t0)+t1), ((w+t0)+t1), g, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t2,c0,_,_,_,_,c5,t⟩ |
    ⟨t2,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((a+b+t0))), (((a+b+t0))+(b+(a+b+t0)+t1)), (((d+t0)+t1)), (((w+t0)+t1)), (g+(b+(a+b+t0)+t1)), .long⟩ := validOf (m := .any) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d6 a b d g t0 t1 w h0 h1 h4 h6 h3 v5 u4
  · have hh : Valid ⟨((b+(a+b+t0)+t1)), (((a+b+t0))+(b+(a+b+t0)+t1)), (((d+t0)+t1)), (((w+t0)+t1)), g, .long⟩ := validOf (m := .any) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d8 a b d g t0 t1 w u4 v5 h3 h6 h0 h4 h1
  · exact d10 a b g t0 t1 t2 w h4 c0 h1 v5 h0 h3 c5
  · exact t
  · exact d12 a b d g t0 t1 w c3 h0 h2 h4 v5 h3 h5
  · exact d14 a b d g t0 t1 w v5 c3 h5 h2 h0 h4 h3

private theorem d1 (a b d g t0 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < 2*w))
  (h3 : (a ≤ t0))
  (h4 : (b+g < w+a))
  (tree : Walk 4 .oneL ⟨b, (a+b+t0), (d+t0), (w+t0), g, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t1,_,_,_,_,_,t⟩ |
    ⟨t1,f1,_,_,_,_,_,_,t⟩ |
    ⟨t1,_,_,c2,_,_,_,t⟩ |
    ⟨t1,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,_,t⟩
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
  · exact d3 a b g t0 w h4 h1 c2
  · exact d4 a b d g t0 t1 w h0 h1 h2 h3 h4 c0 c1 t
  · exact t
  · exact t
  · exact t

theorem one0 (a b d g w : Nat)

  (tree : Walk 5 .one ⟨a, b, d, w, g, .short⟩) : False := by
  obtain ⟨⟨_,v1,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t0,_,_,_,_,_,_,t⟩ |
    ⟨t0,c0,_,_,c3,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,_,t⟩
  · exact t
  · exact t
  · exact t
  · exact d1 a b d g t0 w v1 v3 v4 c0 c3 t
  · exact t
  · exact t
end Five.Cuts
