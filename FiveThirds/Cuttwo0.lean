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
theorem two0 (a b d g w : Nat)

  (tree : Walk 7 .two ⟨a, b, d, w, g, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t0,_,_,_,_,_,_,t⟩ |
    ⟨t0,_,_,_,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,_,t⟩
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
end Five.Cuts
