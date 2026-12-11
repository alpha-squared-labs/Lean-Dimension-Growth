/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCubeModelComparison
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierCubeCharts

/-! Proper models obtained from finite projective-line coordinates by
successive proper morphisms covered by two relatively affine opens. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- A finite map into a product of projective lines, followed on the
source by zero or more proper morphisms admitting two relative affine charts. -/
inductive CompactModelTower (K : Type) [Field K] : {X : Scheme.{0}} → (X ⟶ Spec (.of K)) → Prop
  | cube {X} (q : X ⟶ Spec (.of K)) (n : ℕ) (a : X ⟶ (fourierGluedCube K n).Xbar)
      [IsFinite a] (facBase : a ≫ (fourierGluedCube K n).p = q) : CompactModelTower K q
  | step {X Y} (r : X ⟶ Y) [IsProper r] (q : Y ⟶ Spec (.of K)) [IsProper q]
      (U V : X.Opens) [IsAffineHom (U.ι ≫ r)] [IsAffineHom (V.ι ≫ r)] (cov : U ⊔ V = ⊤)
      (previous : CompactModelTower K q) : CompactModelTower K (r ≫ q)

variable {K R : Type} [Field K] [CommRing R] {U X Y : Scheme.{0}}
  (p : X ⟶ Spec (.of K)) [IsProper p] (i : U ⟶ X) [IsOpenImmersion i] [QuasiCompact i]
  {J : Type*} [Category* J] (F : J ⥤ ModSheaf U R)
  (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj t) = 0)
local notation "H" u:arg d:arg => fourierCompactModuleFunctor u R d

include ann in
/-- Projecting a finite marked graph away from a tower preserves every
compact module and all coefficient transitions. -/
theorem compactGraphTower {q : Y ⟶ Spec (.of K)} (tower : CompactModelTower K q) (d : ℕ) :
    ∀ {Z : Scheme.{0}} (k : U ⟶ Z) [IsOpenImmersion k] [QuasiCompact k] [IsSchemeTheoreticallyDominant k]
      (a : Z ⟶ pullback p q) [IsFinite a], k ≫ a ≫ pullback.fst p q = i →
      Nonempty (F ⋙ H k d ≅ F ⋙ H i d) := by
  induction tower with
  | cube q n b hb => exact fun k _ _ _ a _ w ↦ compactGraphProjection p q i F ann k a w n b hb d
  | @step A B r _ q _ O W _ _ cov prev ih =>
    intro Z k _ _ _ a _ w
    let g := pullback.snd p (r ≫ q)
    let u := pullback.fst p (r ≫ q)
    let v : pullback p (r ≫ q) ⟶ pullback p q :=
      pullback.lift u (g ≫ r) (by rw [Category.assoc]; exact pullback.condition)
    have fst : v ≫ pullback.fst p q = u := pullback.lift_fst ..
    have snd : v ≫ pullback.snd p q = g ≫ r := pullback.lift_snd ..
    have square : IsPullback g v r (pullback.snd p q) := by
      apply IsPullback.of_bot _ snd.symm (IsPullback.of_hasPullback p q).flip
      rw [fst]
      exact (IsPullback.of_hasPullback p (r ≫ q)).flip
    have : IsProper v := MorphismProperty.of_isPullback square (inferInstance : IsProper r)
    let s := a ≫ v
    let ν := s.toImage
    let c := s.imageι
    let t := k ≫ ν
    let f := c ≫ pullback.fst p q
    have fac : t ≫ f = i := by
      change (k ≫ ν) ≫ c ≫ pullback.fst p q = i
      rw [Category.assoc,← Category.assoc ν,s.toImage_imageι,Category.assoc,fst]
      exact w
    have : IsProper (ν ≫ c) := s.toImage_imageι.symm ▸ inferInstanceAs (IsProper (a ≫ v))
    have : IsProper ν := IsProper.of_comp ν c
    have : IsSchemeTheoreticallyDominant ν := isSchemeTheoreticallyDominant_toImage_of_quasiCompact s
    have : IsImmersion (t ≫ f) := fac ▸ inferInstanceAs (IsImmersion i)
    have : IsImmersion t := IsImmersion.of_comp t f
    have : IsOpenImmersion t := denseImmersion_open t
    obtain ⟨e⟩ := ih t c fac
    let pre (V : A.Opens) := a ⁻¹ᵁ (g ⁻¹ᵁ V)
    have aff (V : A.Opens) [IsAffineHom (V.ι ≫ r)] : IsAffineHom ((pre V).ι ≫ ν) := by
      have : IsAffineHom ((g ⁻¹ᵁ V).ι ≫ v) := MorphismProperty.of_isPullback
        ((isPullback_morphismRestrict g V).paste_vert square) (inferInstance : IsAffineHom (V.ι ≫ r))
      have : IsAffineHom (a ∣_ (g ⁻¹ᵁ V)) := MorphismProperty.of_isPullback
        (isPullback_morphismRestrict a (g ⁻¹ᵁ V)).flip (inferInstance : IsAffineHom a)
      have eq : ((pre V).ι ≫ ν) ≫ c = (a ∣_ (g ⁻¹ᵁ V)) ≫ ((g ⁻¹ᵁ V).ι ≫ v) := by
        rw [Category.assoc,s.toImage_imageι,← Category.assoc (a ∣_ _),morphismRestrict_ι,Category.assoc]
      have : IsAffineHom (((pre V).ι ≫ ν) ≫ c) := eq ▸ inferInstance
      exact IsAffineHom.of_comp _ c
    have := aff O
    have := aff W
    have cover : pre O ⊔ pre W = ⊤ := by change (a ≫ g) ⁻¹ᵁ (O ⊔ W) = ⊤; rw [cov]; rfl
    exact ⟨twoChartCompactModules k t ν (sharedOpen_isPullback k t ν rfl) (f ≫ p) F _ _ cover ann d ≪≫ e⟩

include ann in
/-- Two proper towers containing the same open compute isomorphic compact
module diagrams, in all degrees. -/
theorem towerModels_compactGroups (q : Y ⟶ Spec (.of K)) [IsProper q]
    (j : U ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (facBase : i ≫ p = j ≫ q)
    (left : CompactModelTower K p) (right : CompactModelTower K q) (d : ℕ) :
    Nonempty (F ⋙ H i d ≅ F ⋙ H j d) := by
  obtain ⟨Z,k,_,_,_,a,_,b,_,wi,wj⟩ := exists_sharedCompactGraph p q i j facBase
  obtain ⟨e⟩ := compactGraphTower p i F ann right d k a wi
  obtain ⟨e'⟩ := compactGraphTower q j F ann left d k b wj
  exact ⟨e.symm ≪≫ e'⟩

/-- Every finite-type affine scheme over a field admits a compactification
with a closed embedding in a product of projective lines. -/
theorem affine_hasCompactModelTower {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    ∃ C : TauCeti.Compactification f, CompactModelTower K C.p := by
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  obtain ⟨n,a,_,facBase⟩ := fourierAffine_cubeImmersion K f
  let C := TauCeti.Compactification.ofHom a.toImage (a.imageι ≫ (fourierGluedCube K n).p)
    (by rw [← Category.assoc,a.toImage_imageι,facBase])
  exact ⟨C,.cube C.p n a.imageι rfl⟩

end DimensionGrowth.EndpointOrthogonality
