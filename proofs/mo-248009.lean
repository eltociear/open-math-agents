import OMAStatements.S_mo_248009
open OMA.S_mo_248009 in
/-- Evaluate the chart compatibility at q = (x, 0) to get ξ(a x) + left x = a(η x) + right x, so the two classes agree and pull is injective. -/
theorem OMA.solution : type_of% @OMA.S_mo_248009.main := by
  intro T R S H B plusR plusS zeroR zeroS a ξ η left right cl pull eps alb
    ha0 hR hS hcomm hchart hcl he hal hinj
  apply hinj
  rw [he, hal]
  apply hcl
  intro t x
  have h := congrArg Prod.snd (hchart t (x, zeroR))
  simp only [changeChart, liftMap, ha0, hS, hR] at h
  rw [hcomm] at h
  exact h
