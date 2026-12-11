/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Uniform finite-field fibre bounds for four, five, or six independent
quadratic radical outputs at the original pair of nonopposite scalars. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem ternaryQuadraticFull_zero {k : Type} [Field k] (V : Submodule k (Poly k 3))
    (large : 6≤finrank k V) (quad : ∀ g∈V,g.IsHomogeneous 2) (x : Vec k 3)
    (van : ∀g∈V,eval x g=0) : x=0 := by
  let H := homogeneousSubmodule (Fin 3) k 2
  have six : finrank k H=6 := by
    rw [show H=homogeneousSubmodule (Fin 3) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq]
    decide
  have eq : V=H := Submodule.eq_of_le_of_finrank_le (show V≤H from quad) (six ▸ large)
  funext i
  have hom : (X i^2 : Poly k 3).IsHomogeneous 2 := by simpa using (isHomogeneous_X k i).pow 2
  have e := van (X i^2) (eq ▸ hom)
  rw [map_pow,eval_X] at e
  exact (pow_eq_zero_iff (by decide : 2≠0)).mp e

theorem quadricRegularRadical_levelCard {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (d v : Vec k N) (p : Vec k 3) (b r : k) (den : b+r≠0) :
    let S := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
    S.Nonempty → ∃ w : Vec k 3,
      S.card≤{x : Vec k 3 | ∀ Q∈(quadricRadicalOutputMap M B).range,eval x Q=eval w Q}.ncard ∧
      ∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v+(b+r)*eval w (quadricRadicalOutputMap M B c)+
        (b*r/(b+r))*eval p (quadricRadicalOutputMap M B c)=0 := by
  classical
  rintro S ⟨w,hw⟩
  let V := (quadricRadicalOutputMap M B).range
  let z (t : Vec k 3) := t+(r/(b+r)) • p
  let Z := {x : Vec k 3 | ∀ Q∈V,eval x Q=eval (z w) Q}
  have inj : Function.Injective z := fun _ _ e ↦ add_right_cancel e
  have compat (t : Vec k 3) (ht : t∈S) (c : M.mulVecLin.ker) :=
    quadricRegularRadical_compatibility M sym B bh d v p t b r den (Finset.mem_filter.mp ht).2 c
  have sub : (S.image z : Set (Vec k 3))⊆Z := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    rintro Q ⟨c,rfl⟩
    apply mul_left_cancel₀ den
    exact add_left_cancel (a:=c.val ⬝ᵥ v) (add_right_cancel ((compat t ht c).trans (compat w hw c).symm))
  refine ⟨z w,?_,compat w hw⟩
  rw [←Finset.card_image_of_injective S inj,←Set.ncard_coe_finset]
  exact Set.ncard_le_ncard sub

theorem quadricRegularRadical_nonzeroCard {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (two : M.rank+2≤N)
    (d v : Vec k N) (p : Vec k 3) (b r : k) (den : b+r≠0)
    (nonzero : ∃ c : M.mulVecLin.ker,c.val ⬝ᵥ v+(b*r/(b+r))*eval p (quadricRadicalOutputMap M B c)≠0) :
    (Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card≤8*Fintype.card k := by
  classical
  let S := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
  rcases S.eq_empty_or_nonempty with empty|hit
  · change S.card≤_;simp [empty]
  obtain ⟨w,cap,compat⟩ := quadricRegularRadical_levelCard M sym B bh d v p b r den hit
  obtain ⟨c,nz⟩ := nonzero
  have pos : eval w (quadricRadicalOutputMap M B c)≠0 := by
    intro zero
    exact nz (by simpa only [zero,mul_zero,add_zero] using compat c)
  have dim := quadricRadicalOutput_finrank M B ess
  exact cap.trans (ternaryQuadratic_nonzeroLevel_card _ (by omega) (quadricRadicalOutput_homogeneous M B bh) w ⟨_,⟨c,rfl⟩,pos⟩).1

theorem quadricRegularRadical_fibreCard {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B) (four : M.rank+4≤N)
    (d v : Vec k N) (p : Vec k 3) (b r : k) (den : b+r≠0) :
    let S := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
    S.card≤8*Fintype.card k ∧
      (M.rank+5≤N → (∃ c : M.mulVecLin.ker,c.val ⬝ᵥ v+(b*r/(b+r))*eval p (quadricRadicalOutputMap M B c)≠0) →
        S.card≤8) ∧ (M.rank+6≤N → S.card≤8) := by
  classical
  intro S
  rcases S.eq_empty_or_nonempty with empty|hit
  · simp [empty]
  obtain ⟨w,card,compat⟩ := quadricRegularRadical_levelCard M sym B bh d v p b r den hit
  let V := (quadricRadicalOutputMap M B).range
  let Z := {x : Vec k 3 | ∀ Q∈V,eval x Q=eval w Q}
  change S.card≤Z.ncard at card
  have dim : finrank k V+M.rank=N := quadricRadicalOutput_finrank M B essential
  have hom (g : Poly k 3) (hg : g∈V) := quadricRadicalOutput_homogeneous M B bh g hg
  by_cases positive : ∃ Q∈V,eval w Q≠0
  · obtain ⟨small,finite⟩ := ternaryQuadratic_nonzeroLevel_card V (by omega) hom w positive
    exact ⟨card.trans small,fun h _ ↦ card.trans (finite (by omega)),fun h ↦ card.trans (finite (by omega))⟩
  push Not at positive
  obtain ⟨finite,bound⟩ := ternaryQuadrics_regularBase_of_four V (by omega) hom
  have zero : Z={x : Vec k 3 | ∀ g∈V,eval x g=0} := by
    ext x
    exact ⟨fun h g hg ↦ (h g hg).trans (positive g hg), fun h g hg ↦ (h g hg).trans (positive g hg).symm⟩
  have all := (zero ▸ card).trans (ternaryQuadratic_zeroLevel_card V hom finite bound)
  have q := Fintype.card_pos (α:=k)
  refine ⟨by omega,?_,?_⟩
  · rintro _ ⟨c,nz⟩
    have v := compat c
    change c.val ⬝ᵥ _+(b+r)*eval w (quadricRadicalOutputMap M B c)+_=0 at v
    rw [positive _ ⟨c,rfl⟩,mul_zero,add_zero] at v
    exact (nz v).elim
  · intro six
    have sing : Z⊆{0} := fun x hx ↦ ternaryQuadraticFull_zero V (by omega) hom x
      (fun g hg ↦ (hx g hg).trans (positive g hg))
    have cap := card.trans (Set.ncard_le_ncard sing)
    simpa only [Set.ncard_singleton] using cap.trans (by simp)

end DimensionGrowth
