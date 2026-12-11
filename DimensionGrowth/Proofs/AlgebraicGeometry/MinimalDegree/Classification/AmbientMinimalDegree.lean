/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollVertex
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseConeCodimension
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! Excluding the equality case of the minimal-degree bound for the
original spanning singular component in the classification for a spanning singular component. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- A Veronese cone with more than six vector coordinates has a
nonzero translation in its free vertex coordinates. -/
theorem veroneseCone_nonzeroTranslation {S : Set (Vec k n)} (high : 6 < n) (model : veroneseCone S) :
    ∃ v : Vec k n, v ≠ 0 ∧ ∀ x ∈ S, x+v ∈ S := by
  obtain ⟨s,L,eq⟩ := model
  have total : n = s+6 := by simpa only [finrank_prod,finrank_fin_fun] using L.finrank_eq
  let i : Fin s := ⟨0,by omega⟩
  let v := L.symm (Pi.single i 1,0)
  have image : L v = (Pi.single i 1,0) := L.apply_symm_apply _
  have nz : v ≠ 0 := by
    intro zero
    have atI := congrArg (fun z : Vec k s × Vec k 6 ↦ z.1 i) (image.symm.trans ((congrArg L zero).trans (map_zero L)))
    simp at atI
  refine ⟨v,nz,?_⟩
  rw [eq]
  rintro x ⟨a,b,c,h⟩
  exact ⟨a,b,c,by simpa only [map_add,image,Prod.snd_add,add_zero] using h⟩

/-- The degree-five equality in codimension four is impossible for a
spanning singular component in at least eight effective coordinates.
Only the classification in the stated MIN premise is used. -/
theorem spanningSingular_degree_ne_five [IsAlgClosed k] [CharZero k] (minimal : Claim.minimalDegree)
    {F : Poly k n} {S : Set (Vec k n)} (hom : F.IsHomogeneous 3) (full : effective F = n)
    (high : 8 ≤ n) (component : maxSingularComponent F S) (spans : Submodule.span k S = ⊤)
    (dim : affineDim S = ↑(n-4)) (noTranslations : ∀ v : Vec k n, (∀ x ∈ S, x+v ∈ S) → v = 0) :
    ¬coneDegree S (n-5) 5 := by
  intro degree
  rcases minimal k n (n-5) 5 S component.1 component.2.1 spans degree (by omega) with all | ⟨q,hq,eq⟩ | ss | ver
  · rw [all,affineDim_univ] at dim
    have h : n = n-4 := by exact_mod_cast dim
    omega
  · have h := homogeneousQuadric_dimension q hq
    rw [←eq,dim] at h
    have le : n ≤ n-4+1 := by exact_mod_cast h
    omega
  · exact spanningSingular_not_scroll hom full high component.2.2.1 dim ss
  · obtain ⟨v,nz,stable⟩ := veroneseCone_nonzeroTranslation (by omega) ver
    exact nz (noTranslations v stable)

end DimensionGrowth
