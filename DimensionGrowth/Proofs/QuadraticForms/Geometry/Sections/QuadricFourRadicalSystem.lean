/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryExceptionalCut
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricResidueLevels

/-! At most one contracted line occurs for four independent ternary quadrics.
At least three fixed output combinations therefore test whether a nonzero
level can have more than eight affine points. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem ternaryFour_regularSubsystem {k : Type} [Field k] [Fintype k] (V : Submodule k (Poly k 3))
    (rank : finrank k V=4) (quad : ∀ g∈V,g.IsHomogeneous 2) :
    ∃ W : Submodule k (Poly k 3), W≤V ∧ 3≤finrank k W ∧ ∀ w : Vec k 3,
      (∃ g∈W,eval w g≠0) →
      {x : Vec k 3 | ∀ g∈V,eval x g=eval w g}.ncard≤8 := by
  let _ : Module.Finite k V := Submodule.finiteDimensional_of_le
    (show V≤homogeneousSubmodule (Fin 3) k 2 from quad)
  have test (W : Submodule k (Poly k 3)) (sub : W≤V)
      (picked : ∀ M : Poly k 3,M.IsHomogeneous 1 → M≠0 → ternaryLinearMultiples M≤V → W≤ternaryLinearMultiples M)
      (w : Vec k 3) (live : ∃ g∈W,eval w g≠0) :
      {x : Vec k 3 | ∀ g∈V,eval x g=eval w g}.ncard≤8 := by
    obtain ⟨g,hg,nz⟩ := live
    have pos : ∃ g∈V,eval w g≠0 := ⟨g,sub hg,nz⟩
    let K := ternaryLevelKernel V w
    have rk : finrank k K=3 := by have d := ternaryLevelKernel_rank V quad w pos;change finrank k K+1=_ at d;omega
    have inc : K≤V := by rintro _ ⟨v,_,rfl⟩;exact v.property
    have hq (P : Poly k 3) (hp : P∈K) := quad P (inc hp)
    have no (M : Poly k 3) (lin : M.IsHomogeneous 1) (nm : M≠0) : ∃ P∈K,¬M∣P := by
      by_contra! div
      have eq := multiples_of_commonLine K rk hq M lin nm div
      have belongs := picked M lin nm (eq ▸ inc) hg
      rw [←eq] at belongs
      obtain ⟨v,hv,e⟩ := belongs
      apply nz
      exact e ▸ hv
    obtain ⟨fin,n⟩ := ternaryQuadrics_regularBase K (by omega) hq no
    exact (ternaryQuadratic_levelCard_of_projectiveBase V (by omega) quad w pos).2 fin n
  by_cases found : ∃ M : Poly k 3,M.IsHomogeneous 1 ∧ M≠0 ∧ ternaryLinearMultiples M≤V
  · obtain ⟨L,lin,nl,inc⟩ := found
    refine ⟨_,inc,(ternaryLinearMultiples_finrank L nl).ge,test _ inc ?_⟩
    intro M lm nm im
    obtain ⟨c,_,eq⟩ := fourTernary_contractedLine_unique_of_finrank V rank.le lin lm nl nm inc im
    exact (multiples_of_proportional nl nm c eq).symm.le
  · exact ⟨V,le_rfl,by omega,test V le_rfl (fun M lm nm im ↦ False.elim (found ⟨M,lm,nm,im⟩))⟩

theorem quadricFourRadical_subsystem {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (four : M.rank+4=N) :
    ∃ E : Submodule k M.mulVecLin.ker,3≤finrank k E ∧ ∀ (d v : Vec k N) (p : Vec k 3) (b r : k),
      b+r≠0 → (∃ c∈E,c.val ⬝ᵥ v+(b*r/(b+r))*eval p (quadricRadicalOutputMap M B c)≠0) →
      (Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card≤8 := by
  let f := quadricRadicalOutputMap M B
  have dim := quadricRadicalOutput_finrank M B ess
  change finrank k f.range+M.rank=N at dim
  obtain ⟨W,inc,rk,test⟩ := ternaryFour_regularSubsystem f.range (by omega) (quadricRadicalOutput_homogeneous M B bh)
  let E := W.comap f
  have range : E.map f=W := Submodule.map_comap_eq_self inc
  have rE := Submodule.finrank_map_le f (p:=E)
  rw [range] at rE
  refine ⟨E,rk.trans rE,?_⟩
  rintro d v p b r den ⟨c,hc,nc⟩
  let S := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
  rcases S.eq_empty_or_nonempty with empty|hit
  · change S.card≤8;simp [empty]
  obtain ⟨w,card,comp⟩ := quadricRegularRadical_levelCard M sym B bh d v p b r den hit
  apply card.trans (test w ⟨f c,hc,?_⟩)
  intro zero
  apply nc
  simpa only [show eval w (quadricRadicalOutputMap M B c)=0 from zero,mul_zero,add_zero] using comp c

end DimensionGrowth
