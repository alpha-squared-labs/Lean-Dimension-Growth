/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilAmbientDetection
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! Finite free extension of the coefficient ring preserves joint detection by
cohomological evaluations. The scalar coordinate projections and inclusions
are applied before sheafification, so ramification at the boundary is allowed. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings Classical
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom CategoryTheory.Functor
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R L I : Type} [CommRing R] [CommRing L] [Algebra R L] [Fintype I]
  (b : Module.Basis I R L)
local notation "M" => ModuleCat.{0} R
local notation "N" => ModuleCat.{0} L
local notation "h" => algebraMap R L
local notation "E" => ModuleCat.extendScalars.{0,0,0} h
local notation "D" => ModuleCat.restrictScalars.{0} h

/-- The restricted scalar extension in the coordinates of the chosen basis. -/
def scalarCoordinates (A : M) : ↑((E ⋙ D).obj A) ≃ₗ[R] (I → A) := by
  let u := extendScalarsTensor R L A
  let w := ((TensorProduct.congr b.repr (LinearEquiv.refl R A)).trans
    (TensorProduct.finsuppScalarLeft R A I)).trans (Finsupp.linearEquivFunOnFinite R A I)
  let A' := (E).obj A
  letI : Module R A' := ((D).obj A').isModule
  haveI : IsScalarTower R L A' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact (u.restrictScalars R).trans w

theorem scalarCoordinates_tmul (A : M) (a : L) (x : A) (i : I) :
    scalarCoordinates b A (a ⊗ₜ[R,h] x) i = b.repr a i • x := by
  change TensorProduct.finsuppScalarLeft R A I
    ((TensorProduct.congr b.repr (LinearEquiv.refl R A)) (a ⊗ₜ[R] x)) i = _
  rw [TensorProduct.congr_tmul, TensorProduct.finsuppScalarLeft_apply_tmul_apply]
  rfl

def coordinateProjection (i : I) : E ⋙ D ⟶ 𝟭 M where
  app A := ModuleCat.ofHom (X := (E ⋙ D).obj A) (Y := A) ((LinearMap.proj i).comp (scalarCoordinates b A).toLinearMap)
  naturality {A B} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      change scalarCoordinates b B (a ⊗ₜ[R,h] f x) i = f (scalarCoordinates b A (a ⊗ₜ[R,h] x) i)
      rw [scalarCoordinates_tmul,scalarCoordinates_tmul, f.hom.map_smul]
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

open scoped Classical in
def coordinateInclusion (A : M) (i : I) : A ⟶ (E ⋙ D).obj A :=
  ModuleCat.ofHom (X := A) (Y := (E ⋙ D).obj A) ((scalarCoordinates b A).symm.toLinearMap.comp (LinearMap.single R (fun _ : I ↦ ↑A) i))

open scoped Classical in
private theorem sum_projection_inclusion (A : M) :
    ∑ i, (coordinateProjection b i).app A ≫ coordinateInclusion b A i = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply (scalarCoordinates b A).injective
  rw [_root_.map_sum]
  funext i
  change (∑ j, scalarCoordinates b A ((scalarCoordinates b A).symm
    (Pi.single j (scalarCoordinates b A x j)))) i = scalarCoordinates b A x i
  simp [Finset.sum_apply, Pi.single_apply]

def scalarInclusion (i : I) : 𝟭 M ⟶ E ⋙ D where
  app A := coordinateInclusion b A i
  naturality {A B} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (scalarCoordinates b B).injective
    funext j
    have eq := ConcreteCategory.congr_hom ((coordinateProjection b j).naturality f)
      (coordinateInclusion b A i x)
    change scalarCoordinates b B (((E ⋙ D).map f) (coordinateInclusion b A i x)) j =
      f (scalarCoordinates b A (coordinateInclusion b A i x) j) at eq
    change scalarCoordinates b B (coordinateInclusion b B i (f x)) j =
      scalarCoordinates b B (((E ⋙ D).map f) (coordinateInclusion b A i x)) j
    rw [eq]
    change (scalarCoordinates b B ((scalarCoordinates b B).symm (Pi.single i (f x)))) j =
      f (scalarCoordinates b A ((scalarCoordinates b A).symm (Pi.single i x)) j)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    by_cases hji : j = i <;> simp [hji]

private theorem scalarResolution :
    ∑ i, coordinateProjection b i ≫ scalarInclusion b i = 𝟙 (E ⋙ D) := by
  ext A : 2
  rw [NatTrans.app_sum]
  exact sum_projection_inclusion b A

variable {S : Scheme.{0}}
local notation "J" => S.smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
local notation "K" n:arg => presheafToSheaf (J) M ⋙ sheafCompose (J) (forget₂ M Ab) ⋙ Sheaf.functorH.{0} (J) n
local notation "H" T:arg n:arg => sheafCompose (J) (forget₂ (ModuleCat.{0} T) Ab) ⋙ Sheaf.functorH.{0} (J) n
local notation "Ext" => Sheaf.composeAndSheafify (J) (E)

include b in
/-- If evaluations into a fixed scalar sheaf detect ordinary cohomology,
the scalar-extended evaluations still detect after a finite free extension. -/
theorem finiteFreeExtension_detects (F G : Sheaf (J) M) (n : ℕ)
    (scalar : ∀ x : (H R n).obj F, (∀ a : F ⟶ G, (H R n).map a x = 0) → x = 0)
    (x : (H L n).obj ((Ext).obj F))
    (vanish : ∀ a : F ⟶ G, (H L n).map ((Ext).map a) x = 0) : x = 0 := by
  let A := sheafToPresheaf (J) M
  let W := (Functor.whiskeringRight S.Etaleᵒᵖ M M).obj (E ⋙ D)
  let T := A ⋙ (Functor.whiskeringRight S.Etaleᵒᵖ M N).obj (E)
  let compat := (sheafComposeNatIso (J) (D) (sheafificationAdjunction (J) N)
    (sheafificationAdjunction (J) M)).symm
  let c : Ext ⋙ H L n ≅ A ⋙ W ⋙ K n :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft T compat) (H R n)
  let u : A ⋙ K n ≅ H R n :=
    Functor.isoWhiskerRight (asIso (sheafificationAdjunction (J) M).counit) (H R n)
  let y := (c.hom.app F) x
  have zero (a : F ⟶ G) : (K n).map (whiskerRight a.hom (E ⋙ D)) y = 0 := by
    have t := ConcreteCategory.congr_hom (c.hom.naturality a) x
    exact t.symm.trans (by change c.hom.app G ((H L n).map ((Ext).map a) x) = 0; rw [vanish,map_zero])
  let read (i : I) (P : S.Etaleᵒᵖ ⥤ M) : W.obj P ⟶ P := whiskerLeft P (coordinateProjection b i)
  have coordinate (i : I) : (K n).map (read i F.obj) y = 0 := by
    let z := (K n).map (read i F.obj) y
    have det : u.hom.app F z = 0 := by
      apply scalar
      intro a
      have t := ConcreteCategory.congr_hom (u.hom.naturality a) z
      change (H R n).map a (u.hom.app F z) = 0
      refine t.symm.trans ?_
      have comm : read i F.obj ≫ a.hom = whiskerRight a.hom (E ⋙ D) ≫ read i G.obj :=
        whiskerLeft_comp_whiskerRight a.hom (coordinateProjection b i)
      change u.hom.app G ((K n).map a.hom ((K n).map (read i F.obj) y)) = 0
      rw [← Functor.map_comp_apply,comm,Functor.map_comp_apply]
      let post := (K n).map (read i G.obj) ≫ u.hom.app G
      exact (congrArg (fun v ↦ post v) (zero a)).trans post.hom.map_zero
    exact (u.app F).addCommGroupIsoToAddEquiv.injective (det.trans (u.app F).addCommGroupIsoToAddEquiv.map_zero.symm)
  let P := (Functor.whiskeringLeft S.Etaleᵒᵖ M M).obj F.obj ⋙ K n
  let B := P.obj (E ⋙ D)
  let ev : (B ⟶ B) →+ B :=
    { toFun := fun a ↦ a y
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have total := congrArg (fun a ↦ ev (P.map a)) (scalarResolution b)
  rw [P.map_sum,_root_.map_sum ev,P.map_id] at total
  have term (i : I) : ev (P.map (coordinateProjection b i ≫ scalarInclusion b i)) = 0 := by
    change P.map (coordinateProjection b i ≫ scalarInclusion b i) y = 0
    rw [Functor.map_comp_apply]
    exact (congrArg (P.map (scalarInclusion b i)) (coordinate i)).trans (map_zero _)
  have hzero : ev (𝟙 B) = 0 := by simpa only [term,Finset.sum_const_zero] using total.symm
  have hy : y = 0 := (show ev (𝟙 B) = y from rfl).symm.trans hzero
  exact (c.app F).addCommGroupIsoToAddEquiv.injective (hy.trans (c.app F).addCommGroupIsoToAddEquiv.map_zero.symm)


include b in
/-- Detection over the scalar field on the ambient compactification is
enough for detection over any finite free coefficient algebra. -/
theorem ambientPermutationDetected_of_finiteFree {U X : Scheme.{0}} (j : U ⟶ X)
    [IsOpenImmersion j] (V : U.Etale) (scalar : ambientPermutationDetected j R V) :
    ambientPermutationDetected j L V := by
  let Y := (openSite j).obj V
  let F := coverPermutationSheaf R Y
  let G := coverPermutationSheaf R (baseObject X)
  let ext := Sheaf.composeAndSheafify X.smallEtaleTopology (E)
  let H₀ := sheafCompose X.smallEtaleTopology (forget₂ M Ab) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology 2
  let H₁ := sheafCompose X.smallEtaleTopology (forget₂ N Ab) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology 2
  let t := terminalCoverPermutationIso (S := X) R
  let s := coverPermutationCoefficientIso (R := R) Y h
  let u := coverPermutationCoefficientIso (baseObject X) h ≪≫ terminalCoverPermutationIso (S := X) L
  intro x van
  have low (w : H₀.obj F) (hw : ∀ a : F ⟶ G, H₀.map a w = 0) : w = 0 := by
    apply scalar
    intro a
    have eq := hw (a ≫ t.inv)
    exact (H₀.mapIso t).symm.addCommGroupIsoToAddEquiv.injective (by
      change H₀.map t.inv (H₀.map a w) = H₀.map t.inv 0
      rw [← Functor.map_comp_apply,eq,map_zero])
  have high (a : F ⟶ G) : H₁.map (ext.map a) (H₁.map s.inv x) = 0 := by
    apply (H₁.mapIso u).addCommGroupIsoToAddEquiv.injective
    change H₁.map u.hom (H₁.map (ext.map a) (H₁.map s.inv x)) = H₁.map u.hom 0
    rw [← Functor.map_comp_apply,← Functor.map_comp_apply,map_zero]
    exact van _
  have eq := finiteFreeExtension_detects b F G 2 low _ high
  exact (H₁.mapIso s).symm.addCommGroupIsoToAddEquiv.injective (eq.trans (H₁.map s.inv).hom.map_zero.symm)
end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "C" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k

/-- The original arithmetic group in degree two vanishes once the
ordinary scalar evaluations on the single geometric cover detect F₂-classes. -/
theorem arithmeticCompactSecond_of_scalarPermutation (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p) (nt : ψ ≠ 1)
    (detect : ambientPermutationDetected (C).j (ZMod 2) Y) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) := by
  apply arithmeticCompactSecond_of_ambientPermutation m d e ι ψ large nt
  exact ambientPermutationDetected_of_finiteFree (MonoidAlgebra.basis (Multiplicative k) (ZMod 2)) (C).j Y detect

end DimensionGrowth.FixedSquareEllipticOpen

