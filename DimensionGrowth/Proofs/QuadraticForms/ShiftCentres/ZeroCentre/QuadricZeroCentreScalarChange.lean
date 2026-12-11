/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFiniteSums

/-! Exact reindexing of the original nonopposite scalar pair.
The nonzero output predicate is imposed on the original test
v+br/(b+r) D. -/

public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

omit [Fintype k] in
private theorem zeroCentre_recover_scalars (b r : k) (good : b*r*(b+r) ≠ 0) :
    let u := b*r/(b+r)
    let ρ := r/(b+r)
    u ≠ 0 ∧ ρ ≠ 0 ∧ ρ ≠ 1 ∧ u/ρ=b ∧ u/(1-ρ)=r := by
  intro u ρ
  obtain ⟨br,unit⟩ := mul_ne_zero_iff.mp good
  obtain ⟨bn,rn⟩ := mul_ne_zero_iff.mp br
  have comp : 1-ρ=b/(b+r) := by dsimp [ρ]; field_simp; ring
  have n1 : ρ≠1 := fun eq ↦ (div_ne_zero bn unit) (by rw [←comp,eq,sub_self])
  refine ⟨div_ne_zero br unit,div_ne_zero rn unit,n1,?_,?_⟩
  · dsimp [u,ρ]; field_simp
  · rw [comp]; dsimp [u]; field_simp

omit [Fintype k] in
theorem quadricZeroCentre_scalar_inverse (u ρ : k) (nu : u ≠ 0) (nr : ρ ≠ 0) (nr' : ρ ≠ 1) :
    let b := u/ρ
    let r := u/(1-ρ)
    b*r*(b+r) ≠ 0 ∧ b*r/(b+r)=u ∧ r/(b+r)=ρ := by
  intro b r
  have d : 1-ρ ≠ 0 := sub_ne_zero.mpr nr'.symm
  have sum : b+r=u/(ρ*(1-ρ)) := by dsimp [b,r]; field_simp; ring
  have n : b+r ≠ 0 := sum ▸ div_ne_zero nu (mul_ne_zero nr d)
  refine ⟨mul_ne_zero (mul_ne_zero (div_ne_zero nu nr) (div_ne_zero nu d)) n,?_,?_⟩
  · rw [sum]; dsimp [b,r]; field_simp
  · rw [sum]; dsimp [r]; field_simp

open scoped Classical in
theorem quadricZeroCentre_scalarChangeOn (P : k → Prop) [DecidablePred P] (f : k → k → ℂ) :
    (∑ b : k, ∑ r : k, if b*r*(b+r) ≠ 0 ∧ P (b*r/(b+r)) then f b r else 0) =
      ∑ U ∈ Finset.univ.filter (fun U : k ↦ U ≠ 0 ∧ P U),
        ∑ ρ ∈ quadricZeroCentreRatios k, f (U/ρ) (U/(1-ρ)) := by
  classical
  let S := Finset.univ.filter (fun a : k × k ↦ a.1*a.2*(a.1+a.2) ≠ 0 ∧ P (a.1*a.2/(a.1+a.2)))
  let V := Finset.univ.filter (fun U : k ↦ U ≠ 0 ∧ P U)
  let T := V ×ˢ quadricZeroCentreRatios k
  have orig : (∑ a ∈ S, f a.1 a.2) = ∑ b : k, ∑ r : k,
      if b*r*(b+r)≠0 ∧ P (b*r/(b+r)) then f b r else 0 := by
    rw [show S = _ from rfl,Finset.sum_filter,Fintype.sum_prod_type]
  have dest : (∑ a ∈ T, f (a.1/a.2) (a.1/(1-a.2))) =
      ∑ u ∈ V, ∑ ρ ∈ quadricZeroCentreRatios k, f (u/ρ) (u/(1-ρ)) := Finset.sum_product ..
  rw [←orig,←dest]
  symm
  let g (t : k × k) := (t.1/t.2,t.1/(1-t.2))
  let h (t : k × k) := (t.1*t.2/(t.1+t.2),t.2/(t.1+t.2))
  have forward (t : k × k) (ht : t ∈ T) : g t ∈ S ∧ h (g t)=t := by
    obtain ⟨u,r⟩ := Finset.mem_product.mp ht
    obtain ⟨nu,nz⟩ := (Finset.mem_filter.mp u).2
    obtain ⟨r0,r1⟩ := (Finset.mem_filter.mp r).2
    obtain ⟨ok,h1,h2⟩ := quadricZeroCentre_scalar_inverse t.1 t.2 nu r0 r1
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok,h1 ▸ nz⟩,Prod.ext h1 h2⟩
  refine Finset.sum_bij (fun t _ ↦ g t) (fun t ht ↦ (forward t ht).1)
    (fun a ha b hb eq ↦ (forward a ha).2.symm.trans ((congrArg h eq).trans (forward b hb).2)) ?_ (fun _ _ ↦ rfl)
  intro t ht
  obtain ⟨ok,nz⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨nu,nr,nr',hb,hr⟩ := zeroCentre_recover_scalars t.1 t.2 ok
  exact ⟨h t,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,nu,nz⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,nr,nr'⟩⟩,Prod.ext hb hr⟩

open scoped Classical in
theorem quadricZeroCentre_scalarChange (v D : Vec k N) (f : k → k → ℂ) :
    (∑ b : k, ∑ r : k, if b*r*(b+r) ≠ 0 ∧ v+(b*r/(b+r)) • D ≠ 0 then f b r else 0) =
      ∑ U ∈ Finset.univ.filter (fun U : k ↦ U ≠ 0 ∧ v+U • D ≠ 0),
        ∑ ρ ∈ quadricZeroCentreRatios k, f (U/ρ) (U/(1-ρ)) :=
  quadricZeroCentre_scalarChangeOn (k:=k) (fun U : k ↦ v+U • D ≠ 0) f

end DimensionGrowth
