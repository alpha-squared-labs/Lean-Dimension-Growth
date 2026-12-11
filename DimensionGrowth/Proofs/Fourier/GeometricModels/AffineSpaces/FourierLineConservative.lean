/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLinePerverse
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing
import StacksFrontier.Homology.DerivedCategory.IsZero
import StacksFrontier.Algebra.Homology.DerivedCategory.PlusTwoDegreeTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionExact

/-! Detection of ordinary cohomology in each degree under the normalized
Fourier square on bounded constructible complexes. -/

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits CategoryTheory.Triangulated AlgebraicGeometry
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard fourierTransformCommShift isTriangulated_fourierTransform
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (jQ : CompactificationOf (Over.mk (tripleProduct₂₃ (affineLineStructureMap k)
      (affineLineStructureMap k) (affineLineStructureMap k) ≫ pullback.snd (affineLineStructureMap k) (affineLineStructureMap k))))
    (z : ∑ a : k, ψ a = 0) (u : IsUnit (Fintype.card k : Λ))
local notation "A₀" => EtaleModules.{0,0} Λ (Spec (.of (Polynomial k)))
local notation "D₀" => DerivedCategory.Plus (A₀)
local notation "Φ" => fourierTransform k Λ ψ B o j
local notation "G" => (Φ) ⋙ (Φ)
local notation "N" => normalizedLineTransform k Λ ψ B o j
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "S" q:arg => DerivedCategory.Plus.singleFunctor (A₀) q

include jQ z u in
private theorem singleReflect (q : ℤ) (M : A₀) (hc : IsConstructibleEtaleModule Λ M)
    (hM : IsZero ((H (2+q)).obj ((G).obj ((S q).obj M)))) : IsZero M := by
  obtain ⟨eq⟩ := Stacks.DerivedCategoryPlus.nonempty_homology_map_singleFunctor_iso (G) q (2+q) 2 (by omega) M
  exact isZero_of_isZero_homology_two_fourierTransform_comp k Λ ψ B o z u j jQ M
    (finite_globalSections_inverseImage_of_isConstructible Λ hc) (hM.of_iso eq.symm)

include jQ z u in
private theorem squareReflect (a : ℤ) (n : ℕ) (X : D₀) (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (hc : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((H q).obj X)) (i : ℤ)
    (zero : IsZero ((H (2+i)).obj ((G).obj X))) : IsZero ((H i).obj X) := by
  let t := DerivedCategory.Plus.TStructure.t (C := A₀)
  induction n generalizing X i with
  | zero =>
    have : X.IsLE a := by simpa using hi
    by_cases b : i = a
    · subst i
      obtain ⟨M,⟨e⟩⟩ := Stacks.BoundedCohomologicalDimension.exists_iso_plus_singleFunctor_obj X a
      let eq := (H a).mapIso e ≪≫ (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := A₀) a).app M
      have hM := (IsConstructibleEtaleModule Λ).prop_of_iso eq (hc _ le_rfl (by simp))
      exact (singleReflect k Λ ψ B o j jQ z u a M hM (zero.of_iso ((H (2+a)).mapIso ((G).mapIso e.symm)))).of_iso eq
    · rcases lt_or_gt_of_ne b with l|h
      · exact DerivedCategory.Plus.isZero_homology_of_isGE X a i l
      · exact DerivedCategory.Plus.isZero_homology_of_isLE X a i h
  | succ n ih =>
    let b : ℤ := a+n+1
    have hi' : X.IsLE b := by simpa [b,Nat.cast_succ,add_assoc] using hi
    by_cases large : b < i
    · exact DerivedCategory.Plus.isZero_homology_of_isLE X b i large
    let T := (t.triangleLEGE (a+n) b rfl).obj X
    have dist := t.triangleLEGE_distinguished (a+n) b rfl X
    have mapped := (G).map_distinguished _ dist
    have l₁ : T.obj₁.IsGE a := by change ((t.truncLE (a+n)).obj X).IsGE a; infer_instance
    have h₁ : T.obj₁.IsLE (a+n) := by change ((t.truncLE (a+n)).obj X).IsLE (a+n); infer_instance
    have l₃ : T.obj₃.IsGE b := by change ((t.truncGE b).obj X).IsGE b; infer_instance
    have h₃ : T.obj₃.IsLE b := by change ((t.truncGE b).obj X).IsLE b; infer_instance
    let e₁ (q : ℤ) (low : q ≤ a+n) : (H q).obj T.obj₁ ≅ (H q).obj X :=
      @asIso _ _ _ _ ((H q).map ((t.truncLEι (a+n)).app X)) (Stacks.BoundedCohomologicalDimension.isIso_plus_homologyMap_truncLEι X _ q low)
    let e₃ : (H b).obj X ≅ (H b).obj T.obj₃ :=
      @asIso _ _ _ _ ((H b).map ((t.truncGEπ b).app X)) (DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app b b le_rfl X)
    have finite₁ (q : ℤ) (l : a ≤ q) (h : q ≤ a+n) := (IsConstructibleEtaleModule Λ).prop_of_iso (e₁ q h).symm
      (hc q l (by push_cast; omega))
    obtain ⟨M,⟨e⟩⟩ := Stacks.BoundedCohomologicalDimension.exists_iso_plus_singleFunctor_obj T.obj₃ b
    let eM := e₃ ≪≫ (H b).mapIso e ≪≫ (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := A₀) b).app M
    have cm := (IsConstructibleEtaleModule Λ).prop_of_iso eM (hc b (by dsimp [b]; omega) (by dsimp [b]; omega))
    by_cases same : i = b
    · subst i
      have off := normalizedLineSquare_vanishes k Λ ψ B o j jQ z u T.obj₁ a n l₁ h₁ finite₁ (b+1)
        (DerivedCategory.Plus.isZero_homology_of_isLE T.obj₁ (a+n) _ (by dsimp [b]; omega))
      have v₁ : IsZero ((H (2+(b+1))).obj ((G).obj T.obj₁)) := off.of_iso
        (normalizedLineSquareCohomologyIso k Λ ψ B o j T.obj₁ (b+1)).symm
      have ex := (H 0).homologySequence_exact₃ _ mapped (2+b) (2+(b+1)) (by omega)
      have v₃ := ex.isZero_X₂ (zero.eq_of_src _ _) (v₁.eq_of_tgt _ _)
      exact (singleReflect k Λ ψ B o j jQ z u b M cm (v₃.of_iso ((H (2+b)).mapIso ((G).mapIso e.symm)))).of_iso eM
    · have v₃ : IsZero ((H (1+i)).obj ((G).obj T.obj₃)) := by
        obtain ⟨shift⟩ := Stacks.DerivedCategoryPlus.nonempty_homology_map_singleFunctor_iso (G) b (1+i) (1+i-b) (by omega) M
        exact (isZero_homology_fourierTransform_comp k Λ ψ B o z u j jQ M
          (finite_globalSections_inverseImage_of_isConstructible Λ cm) (1+i-b) (by omega)).of_iso
          ((H (1+i)).mapIso ((G).mapIso e) ≪≫ shift)
      have ex := (H 0).homologySequence_exact₁ _ mapped (1+i) (2+i) (by omega)
      exact (ih T.obj₁ l₁ h₁ finite₁ i (ex.isZero_X₂ (v₃.eq_of_src _ _) (zero.eq_of_tgt _ _))).of_iso
        (e₁ i (by dsimp [b] at same large; omega)).symm

include jQ z u in
/-- For a bounded constructible complex, each ordinary cohomology sheaf
vanishes exactly when the same cohomology sheaf of the normalized square does. -/
theorem normalizedLineSquare_vanishes_iff (X : D₀) (a : ℤ) (n : ℕ) (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (hc : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((H q).obj X)) (i : ℤ) :
    IsZero ((H i).obj ((N).obj ((N).obj X))) ↔ IsZero ((H i).obj X) :=
  ⟨fun h ↦ squareReflect k Λ ψ B o j jQ z u a n X lo hi hc i
    (h.of_iso (normalizedLineSquareCohomologyIso k Λ ψ B o j X i).symm),
    normalizedLineSquare_vanishes k Λ ψ B o j jQ z u X a n lo hi hc i⟩

include jQ z u in
/-- A single normalized transform detects the zero object among bounded
complexes with constructible cohomology. -/
theorem normalizedLine_detectsZero (X : D₀) (a : ℤ) (n : ℕ) (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (hc : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((H q).obj X))
    (zero : IsZero ((N).obj X)) : IsZero X := by
  let F := (Φ) ⋙ shiftFunctor (D₀) (1:ℤ)
  have z₂ := F.map_isZero zero
  have zx : IsZero X.obj := (DerivedCategory.isZero_iff_forall_isZero_homology _).mpr
    fun i ↦ (normalizedLineSquare_vanishes_iff k Λ ψ B o j jQ z u X a n lo hi hc i).mp ((H i).map_isZero z₂)
  rw [IsZero.iff_id_eq_zero]
  apply DerivedCategory.Plus.ι.map_injective
  exact zx.eq_of_src _ _

include jQ z u in
/-- On bounded constructible complexes the normalized Fourier transform
reflects isomorphisms. The cone is bounded and constructible by the long
exact cohomology sequence. -/
theorem normalizedLine_reflectsIso {X Y : D₀} (f : X ⟶ Y) (a : ℤ) (n : ℕ)
    [X.IsGE a] [Y.IsGE a] [X.IsLE (a+n)] [Y.IsLE (a+n)]
    (cx : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj X))
    (cy : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj Y)) (hf : IsIso ((N).map f)) : IsIso f := by
  obtain ⟨Z,g,h,dist⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle f
  let T := Triangle.mk f g h
  have ex (i : ℤ) := (H 0).homologySequence_exact₃ T dist i (i+1) rfl
  have low : Z.IsGE (a-1) := (DerivedCategory.Plus.isGE_iff ..).mpr fun i l ↦
    (ex i).isZero_X₂ ((DerivedCategory.Plus.isZero_homology_of_isGE Y a i (by omega)).eq_of_src _ _)
      ((DerivedCategory.Plus.isZero_homology_of_isGE X a (i+1) (by omega)).eq_of_tgt _ _)
  have high : Z.IsLE ((a-1)+(n+1:ℕ)) := (DerivedCategory.Plus.isLE_iff ..).mpr fun i h ↦
    (ex i).isZero_X₂ ((DerivedCategory.Plus.isZero_homology_of_isLE Y (a+n) i (by push_cast at h; omega)).eq_of_src _ _)
      ((DerivedCategory.Plus.isZero_homology_of_isLE X (a+n) (i+1) (by push_cast at h; omega)).eq_of_tgt _ _)
  let P := IsConstructibleEtaleModule (X := Spec (.of (Polynomial k))) Λ
  have : P.IsSerreClass := lineConstructibleSerre k Λ
  have cz (q : ℤ) : P ((H q).obj Z) := P.prop_X₂_of_exact (ex q) (cy q) (cx (q+1))
  have : IsIso ((shiftFunctor (D₀) (1:ℤ)).map ((Φ).map f)) := hf
  have : IsIso ((Φ).map f) := isIso_of_reflects_iso _ (shiftFunctor (D₀) (1:ℤ))
  have zΦ : IsZero ((Φ).obj Z) := Triangle.isZero₃_of_isIso₁ _ ((Φ).map_distinguished _ dist) (inferInstanceAs (IsIso ((Φ).map f)))
  exact (Triangle.isZero₃_iff_isIso₁ T dist).mp (normalizedLine_detectsZero k Λ ψ B o j jQ z u Z (a-1) (n+1) low high
    (fun q _ _ ↦ cz q) ((shiftFunctor (D₀) (1:ℤ)).map_isZero zΦ))

end DimensionGrowth.Fourier
