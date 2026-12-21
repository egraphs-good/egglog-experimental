import Lean

namespace RankedMonoidFold

variable {Cost : Type} (combine : Cost → Cost → Cost) (identity : Cost)
variable (assoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
variable (leftId : ∀ a, combine identity a = a)
variable (rightId : ∀ a, combine a identity = a)

theorem foldl_shift (costs : List Cost) (head : Cost) :
    costs.foldl combine head = combine head (costs.foldl combine identity) := by
  induction costs generalizing head with
  | nil => simp [rightId]
  | cons cost costs ih =>
    simp only [List.foldl_cons]
    rw [ih (combine head cost), ih (combine identity cost), leftId, assoc]

theorem score_replaced_slot (head replacement : Cost) (before after : List Cost) :
    (before ++ replacement :: after).foldl combine head =
      combine (combine (before.foldl combine head) replacement) (after.foldl combine identity) := by
  rw [List.foldl_append, List.foldl_cons]
  exact foldl_shift combine identity assoc leftId rightId after
    (combine (before.foldl combine head) replacement)

#print axioms score_replaced_slot

end RankedMonoidFold
