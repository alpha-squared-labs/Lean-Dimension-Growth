/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootModifiedChart

/-! Affine quotient charts of the actual compactification of the
Artin–Schreier cover on the finite-root face. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A]

/-- The closed scheme cut out by the computed ideal is an open chart
of the scheme-theoretic image, with its pullback square. -/
theorem quotientChart_of_imageIdeal {X Y : Scheme} (i : X ⟶ Y) (u : Spec (.of A) ⟶ Y) [IsOpenImmersion u]
    (J : Ideal A) (eqn : i.ker.comap u = affineBoundaryIdeal J) :
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    ∃ t : Spec (.of (A ⧸ J)) ⟶ i.image, IsOpenImmersion t ∧ IsPullback j t u i.imageι := by
  intro j
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have kerEq : i.imageι.ker.comap u = j.ker := by
    rw [Scheme.Hom.imageι,Scheme.IdealSheafData.ker_subschemeι,eqn]
    exact (affineBoundaryIdeal_ker _).trans (by rw [Ideal.mk_ker]) |>.symm
  have le : i.imageι.ker ≤ (j ≫ u).ker := by rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,kerEq]
  let t := IsClosedImmersion.lift i.imageι (j ≫ u) le
  have sq := isPullback_of_isClosedImmersion j i.imageι t u (IsClosedImmersion.lift_fac _ _ _).symm kerEq
  exact ⟨t,MorphismProperty.of_isPullback (P:=@IsOpenImmersion) sq inferInstance,sq⟩

variable {k : Type} [Field k] (m d : ℕ)

/-- Spatial homogeneity and the independent top coefficient prevent a
vertical component of the universal equation on every finite-root chart. -/
theorem universalFiniteRoot_noFactor (a : Fin (m+1)) (q : ℕ) :
    ¬ (X (Fin.succ (0:Fin (m+1))) : Poly (CoeffRing k (m+1) (d+1)) (m+2)) ∣
      finiteRootEquation a (universalPhase k (m+1) (d+1)) (d+1) q := by
  let F : Poly k (m+1) := (X a)^(d+1)
  have hom : F.IsHomogeneous (d+1) := isHomogeneous_X_pow a (d+1)
  let φ := (coefficients k (m+1) (d+1) F).toRingHom
  let v : Fin (m+2) → k := Fin.cons 0 (Fin.cons 0 (fun _ ↦ 0))
  intro dv
  have specialized := map_dvd (MvPolynomial.map φ) dv
  rw [map_X,finiteRootEquation_map,specialize_universalPhase k (m+1) (d+1) F hom.totalDegree_le] at specialized
  obtain ⟨H,eq⟩ := specialized
  have atv := congrArg (eval v) eq
  change eval (Fin.cons (0:k) (Fin.cons 0 (fun _ : Fin m ↦ 0))) _ = _ at atv
  rw [finiteRootEquation_at_boundary] at atv
  change -eval (Fin.cons 0 _) (homogenized F (d+1)) = _ at atv
  rw [homogenized_atZero,homogeneousComponent_eq_self hom] at atv
  simp [F,v] at atv

/-- Every finite-root spatial chart of the modified universal cover is
the indicated hypersurface, already over the entire coefficient scheme. -/
theorem finiteRootUniversalCompactificationChart [Fintype k] (a : Fin (m+1)) :
    let R := CoeffRing k (m+1) (d+1)
    let A := Poly R (m+2)
    let F := universalPhase k (m+1) (d+1)
    let N := Fintype.card k
    let J : Ideal A := Ideal.span {finiteRootEquation a F (d+1) (N-1)}
    let i := modifiedCoverImmersion R (m+1) (d+1) N (Stacks.ArtinSchreier.poly k F)
    let u := finiteRootModifiedSpatialChart R m a (d+1) N
    ∃ t : Spec (.of (A ⧸ J)) ⟶ i.image, IsOpenImmersion t ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) t u i.imageι := by
  intro R A F N J i u
  apply quotientChart_of_imageIdeal i u J
  have e : Stacks.ArtinSchreier.poly k F = finiteRootUnivariate F (N-1) := by
    have hN : N-1+1 = N := Nat.sub_add_cancel Fintype.card_pos
    simp only [Stacks.ArtinSchreier.poly,finiteRootUnivariate,hN]
    ring
  change (modifiedCoverImmersion R (m+1) (d+1) N (Stacks.ArtinSchreier.poly k F)).ker.comap u = _
  rw [e,finiteRootModification_chart_ker]
  exact finiteRootChartImage R m a F (d+1) (N-1) (degree_affineFromCoefficients _) (universalFiniteRoot_noFactor m d a (N-1))

end DimensionGrowth.WeilDeformation
