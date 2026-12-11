/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteCubeModel
import TauCeti.Topology.KrullDimension.Irreducible
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineChartMorphisms
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineDimension
import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension

/-! Field base change, density and dimension for the explicit product of projective lines. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K L : Type} [Field K] [Field L]

/-- The glued coordinate compactifications form cartesian squares under field extension. -/
theorem fourierGluedCube_baseChange (φ : Spec (.of L) ⟶ Spec (.of K)) (d : ℕ) :
    ∃ h : (fourierGluedCube L d).Xbar ⟶ (fourierGluedCube K d).Xbar,
      IsPullback h (fourierGluedCube L d).p (fourierGluedCube K d).p φ := by
  induction d with
  | zero =>
    let p := (fourierGluedCube L 0).p
    let q := (fourierGluedCube K 0).p
    have : IsIso p := inferInstanceAs (IsIso (𝔸(Fin 0; Spec (.of L)) ↘ Spec (.of L)))
    have : IsIso q := inferInstanceAs (IsIso (𝔸(Fin 0; Spec (.of K)) ↘ Spec (.of K)))
    exact ⟨p ≫ φ ≫ inv q,IsPullback.of_vert_isIso ⟨by change (p ≫ φ ≫ inv q) ≫ q = p ≫ φ; simp⟩⟩
  | succ d ih =>
    obtain ⟨h,H⟩ := ih
    let p := (fourierGluedCube L d).p
    let q := (fourierGluedCube K d).p
    let a := projectiveLine L ↘ Spec (.of L)
    let b := projectiveLine K ↘ Spec (.of K)
    let r := (Spec.preimage φ).hom
    let l := projectiveLineMap r
    have B : IsPullback l a b φ := by simpa [r,l] using isPullback_projectiveLineMap r
    let m := pullback.map p a q b h l φ H.w.symm B.w.symm
    have ext := (IsPullback.of_hasPullback p a).flip.paste_horiz B
    have sq : IsPullback m (pullback.fst p a) (pullback.fst q b) h := by
      apply IsPullback.of_right _ (by simp [m]) (IsPullback.of_hasPullback q b).flip
      rw [show h ≫ q = p ≫ φ from H.w]
      simpa only [m,pullback.map_snd] using ext
    exact ⟨m,sq.paste_vert H⟩

/-- The affine coordinate open is schematically dense in every dimension. -/
theorem fourierGluedCube_dense (K : Type) [Field K] (d : ℕ) : IsSchemeTheoreticallyDominant (fourierGluedCube K d).j := by
  have : IsSchemeTheoreticallyDominant (projectiveLineXChart K) := IsSchemeTheoreticallyDominant.of_isDominant _
  have : IsSchemeTheoreticallyDominant (fourierGluedLineCompactification K).j := by
    dsimp only [fourierGluedLineCompactification,TauCeti.Compactification.precomp_j]
    infer_instance
  induction d with
  | zero => change IsSchemeTheoreticallyDominant (𝟙 _); infer_instance
  | succ d ih =>
    change IsSchemeTheoreticallyDominant ((EndpointOrthogonality.splitFreeCoordinates (Spec (.of K)) d).hom ≫
      ((fourierGluedCube K d).prod (fourierGluedLineCompactification K)).j)
    infer_instance

/-- The d-fold coordinate compactification has Krull dimension d. -/
theorem fourierGluedCube_dimension (K : Type) [Field K] (d : ℕ) : topologicalKrullDim (fourierGluedCube K d).Xbar = d := by
  let P := fourierGluedCube K d
  have := fourierGluedCube_dense K d
  have : IsDominant P.j := inferInstance
  exact ((topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K P.p P.j P.j.denseRange).antisymm
    P.j.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans (by simpa using topologicalKrullDim_affineSpace_of_finite K (Fin d))

/-- A finite map to the coordinate compactification from a source of the same dimension is surjective. -/
theorem fourierGluedCube_finiteSurjective (K : Type) [Field K] (d : ℕ) {X : Scheme.{0}}
    (h : X ⟶ (fourierGluedCube K d).Xbar) [IsFinite h] (dim : topologicalKrullDim X = d) : Surjective h := by
  let P := fourierGluedCube K d
  have := fourierGluedCube_dense K d
  have : IsDominant P.j := inferInstance
  have : IrreducibleSpace P.Xbar := by
    apply (irreducibleSpace_def _).mpr
    have r := (IrreducibleSpace.isIrreducible_univ (𝔸(Fin d; Spec (.of K)))).image P.j P.j.continuous.continuousOn
    change IsIrreducible (Set.univ : Set P.Xbar)
    simpa only [Set.image_univ,P.j.denseRange.closure_range] using r.closure
  have : IsFinite (h.toImage ≫ h.imageι) := by rw [Scheme.Hom.toImage_imageι]; infer_instance
  have : IsFinite h.toImage := IsFinite.of_comp h.toImage h.imageι
  have hit : DenseRange h := by
    by_contra fail
    have off : ¬ DenseRange h.imageι := fun dense ↦ fail (by
      rw [← h.toImage_imageι]
      exact dense.comp h.toImage.denseRange h.imageι.continuous)
    have bound := h.imageι.isClosedEmbedding.isInducing.topologicalKrullDim_add_one_le off
    have dimImage : (d : WithBot ℕ∞) ≤ topologicalKrullDim h.image := dim.symm.trans_le (quasiFinite_dimension_le h.toImage)
    have le : ((d : WithBot ℕ∞)+1) ≤ (d : WithBot ℕ∞) := calc
      _ ≤ topologicalKrullDim h.image + 1 := add_le_add_left dimImage 1
      _ ≤ _ := bound.trans_eq (fourierGluedCube_dimension K d)
    exact Nat.not_succ_le_self d (by exact_mod_cast le)
  exact ⟨Set.range_eq_univ.mp (h.isClosedMap.isClosed_range.closure_eq.symm.trans hit.closure_range)⟩

private theorem fourierCubePullbackFactor {T S D X V : Scheme.{0}} (p : X ⟶ S) (v : D ⟶ S) (t : T ⟶ D)
    {j : V ⟶ X} {q : V ⟶ T} (H : IsPullback j q p (t ≫ v)) :
    ∃ k : V ⟶ pullback v p, IsPullback k q (pullback.fst v p) t := by
  let k := pullback.lift (q ≫ t) j ((Category.assoc _ _ _).trans H.w.symm)
  refine ⟨k,IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback v p).flip⟩
  simpa only [k,pullback.lift_snd] using H

/-- After any field-valued base change of the intermediate pencil, its fibre is finite
 over the same number of projective coordinate lines over the new field. -/
theorem fourierFiniteCube_fieldFibre (e : ℕ) {Y C D : Scheme.{0}} (b : D ⟶ Spec (.of K))
    (v : C ⟶ D) [IsSeparated v] (g : Y ⟶ C) (h : Y ⟶ pullback b (fourierGluedCube K e).p) [IsFinite h]
    (fac : g ≫ v = h ≫ pullback.fst _ _) (t : Spec (.of L) ⟶ C) :
    ∃ a : pullback g t ⟶ (fourierGluedCube L e).Xbar, IsFinite a := by
  let p := (fourierGluedCube K e).p
  let q := (fourierGluedCube L e).p
  let u := pullback.fst b p
  let m := pullback.lift g h fac
  let n := pullback.fst v u
  have : IsSeparated (pullback.snd v u) := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsSeparated v))
  have : IsFinite (m ≫ pullback.snd v u) := by rw [show m ≫ _ = h from pullback.lift_snd _ _ _]; infer_instance
  have : IsFinite m := IsFinite.of_comp m (pullback.snd v u)
  obtain ⟨j,H⟩ := fourierGluedCube_baseChange ((t ≫ v) ≫ b) e
  obtain ⟨k,B⟩ := fourierCubePullbackFactor p b (t ≫ v) H
  obtain ⟨w,Cw⟩ := fourierCubePullbackFactor u v t B
  have mn : m ≫ n = g := pullback.lift_fst _ _ _
  have eq : (pullback.fst g t ≫ m) ≫ n = pullback.snd g t ≫ t := by rw [Category.assoc,mn,pullback.condition]
  let a := Cw.lift (pullback.fst g t ≫ m) (pullback.snd g t) eq
  have cart : IsPullback (pullback.fst g t) a m w := by
    apply IsPullback.of_bot _ (Cw.lift_fst _ _ _).symm Cw
    change IsPullback (pullback.fst g t) (a ≫ q) (m ≫ n) t
    rw [show a ≫ q = pullback.snd g t from Cw.lift_snd _ _ _,mn]
    exact IsPullback.of_hasPullback g t
  exact ⟨a,MorphismProperty.of_isPullback cart (inferInstanceAs (IsFinite m))⟩

end DimensionGrowth
