/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonFibreFirst
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricFrobenius
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

/-! Weak Lefschetz on the finite constant groups, with the geometric
Frobenius of the original finite field acting on both sides. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MvPolynomial
open Stacks.Frobenius Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
open Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.Marmon
open EtaleSiteComparison
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k : Type} [Field k] [Fintype k] {N r : ℕ}
local notation "K" => Alg k
local notation "ambient" N:arg => AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) (K))
local notation "σq" => FiniteField.frobeniusAlgEquivOfAlgebraic k (K)

/-- The endomorphism of geometric projective space over the finite
field: inverse Frobenius on coefficients followed by absolute Frobenius. -/
@[expose] def ambientGeometricFrobenius (N p q : ℕ)
    [Fact p.Prime] [CharP k p] : ambient N ⟶ ambient N :=
  ambientConjugation (n := N+1) (σq) ≫ absoluteFrobeniusPow _ p
    (isInCharacteristic_of_over (p := p) (Over.mk (projToSpecCoeff (K) N ≫ specAlgebraMap k (K)))) q

variable (fs : Fin (r+1) → Poly k (N+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1))
local notation "D" => (fun i ↦ ds i+1)
local notation "degrees" => (fun i ↦ (hom i).map (algebraMap k (K)))
local notation "fsK" => (fun i ↦ geometric (fs i))
local notation "inc" => fibreInclusion (fsK) (D) (degrees)
local notation "π" => projectiveProjection k fs (D) hom
local notation "sq" => fibreBaseProjection_isPullback (S := K) fs (D) hom
local notation "Y" => fieldBaseChange (Over.mk (π)) (K)
local notation "res" => (sq).isoPullback.inv ≫ (inc)
local notation "line" m:arg X:arg => constantModuleSheaf (ZMod m) (Scheme.smallEtaleTopology X)

omit [Fintype k] in
private theorem fibreConjugation_inclusion (σ : (K) ≃ₐ[k] (K)) :
    fibreConjugation fs (D) hom σ ≫ (inc) = (inc) ≫ ambientConjugation σ := by
  unfold fibreConjugation fibreInclusion ambientConjugation
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1

/-- This is a square of scheme morphisms, prior to taking cohomology. -/
theorem geometricFibre_frobenius_inclusion (p q : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^q) :
    geometricFrobeniusBaseChange (Over.mk (π)) (K) p q card ≫ (res) =
      (res) ≫ ambientGeometricFrobenius (k := k) N p q := by
  let A := baseChangedGeometricFrobenius (sq) p q card
  let B := geometricFrobeniusBaseChange (Over.mk (π)) (K) p q card
  have comp : A ≫ (sq).isoPullback.hom = (sq).isoPullback.hom ≫ B := by
    apply pullback.hom_ext
    · rw [Category.assoc, (sq).isoPullback_hom_fst, Category.assoc]
      erw [geometricFrobeniusBaseChange_comp_fst, ← Category.assoc, (sq).isoPullback_hom_fst]
      exact (sq).lift_fst _ _ _
    · rw [Category.assoc, (sq).isoPullback_hom_snd, Category.assoc]
      erw [geometricFrobeniusBaseChange_comp_snd, (sq).isoPullback_hom_snd]
      exact (sq).lift_snd _ _ _
  have equiv : B ≫ (sq).isoPullback.inv = (sq).isoPullback.inv ≫ A := by
    rw [← cancel_epi (sq).isoPullback.hom, ← Category.assoc, ← comp]
    simp
  change B ≫ _ = _
  rw [← Category.assoc, equiv, Category.assoc]
  have : CharP (K) p := charP_of_injective_algebraMap (algebraMap k (K)).injective p
  dsimp only [A]
  rw [baseChangedGeometricFrobenius_eq (sq) p q card (σq) (fun _ ↦ rfl),
    ← fibreConjugation_eq_baseChangedConstantMap, Category.assoc]
  let hP := isInCharacteristic_of_over (p := p) (Over.mk (projToSpecCoeff (K) N ≫ specAlgebraMap k (K)))
  erw [absolutePower_naturality p (inc) _ hP q]
  erw [← Category.assoc (fibreConjugation fs (D) hom (σq)), fibreConjugation_inclusion]
  simp [ambientGeometricFrobenius, Category.assoc]

/-- In every degree below the dimension, the finite restriction on
the actual base-changed fibre is an additive equivalence intertwining
the two geometric Frobenius maps. -/
theorem geometricFibre_frobenius_restriction [NeZero (2 : K)] (inputs : OpenBinaryDualityInputs (K))
    [GeometricallyIntegral (π)] (dimension : affineDim (locus (fsK)) = ↑(N-r))
    (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
    (a i : ℕ) (low : i < N-(r+1)) :
    ∃ E : Ext (line (2^(a+1)) (ambient N)) (line (2^(a+1)) (ambient N)) i ≃+
      Ext (line (2^(a+1)) (Y)) (line (2^(a+1)) (Y)) i,
      ∀ x, E (constantExtRestriction (ZMod (2^(a+1))) (ambientGeometricFrobenius (k := k) N p q) i x) =
        constantExtRestriction (ZMod (2^(a+1))) (geometricFrobeniusBaseChange (Over.mk (π)) (K) p q card) i (E x) := by
  let m := 2^(a+1)
  have : NeZero m := ⟨pow_ne_zero _ (by decide)⟩
  let base := pullback.snd (π) (specAlgebraMap k (K))
  have : IsIntegral (Y) := GeometricallyIntegral.isIntegral_of_subsingleton base
  let f := constantExtRestriction (ZMod m) (res) i
  have bij : Function.Bijective f := by
    have weak := (projectiveFibre_constantExtRestriction inputs (fsK) ds (degrees) (by omega) dimension a i low.le).2 low
    have eq : f = (constantExtRestriction (ZMod m) (sq).isoPullback.inv i).comp
        (constantExtRestriction (ZMod m) (inc) i) :=
      AddMonoidHom.ext fun x ↦ (finiteConstantRestriction_composite m (inc) (sq).isoPullback.inv i x).symm
    rw [eq]
    exact (finiteConstantRestriction_of_isIso (sq).isoPullback.inv m i).comp weak
  refine ⟨AddEquiv.ofBijective f bij, fun x ↦ ?_⟩
  exact (finiteConstantRestriction_naturality m (res) _ _ (geometricFibre_frobenius_inclusion fs ds hom p q card) i x).symm

/-- The finite Tate calculation on projective space in degrees `1 < i < N`.
In even degrees the groups at every precision are cyclic and Frobenius acts
by the corresponding power of the field size. In odd degrees the mod-two
group is zero. -/
@[expose] def ambientFiniteTate (N p q : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  ∀ i : ℕ, 1 < i → i < N → if i % 2 = 0 then
    (∀ a : ℕ, Nonempty (Ext (line (2^(a+1)) (ambient N)) (line (2^(a+1)) (ambient N)) i ≃+ ZMod (2^(a+1)))) ∧
    (∀ (a : ℕ) (x : Ext (line (2^(a+1)) (ambient N)) (line (2^(a+1)) (ambient N)) i),
      constantExtRestriction (ZMod (2^(a+1))) (ambientGeometricFrobenius (k := k) N p q) i x =
        (Fintype.card k)^(i/2) • x)
  else Subsingleton (Ext (line 2 (ambient N)) (line 2 (ambient N)) i)

/-- The positive low-degree input on every geometrically integral arithmetic
fibre follows from the same finite calculation on its ambient space. -/
theorem projectiveFiniteTate_of_ambient [NeZero (2 : K)] (inputs : OpenBinaryDualityInputs (K)) {b : ℕ}
    (deg : Fin (r+1) → Fin (b+1)) (f : Fin (r+1) → Poly k (N+1))
    (h : ∀ j, (f j).IsHomogeneous (deg j)) (pos : ∀ j, 0 < (deg j).val)
    [GeometricallyIntegral (projectiveProjection k f (fun j ↦ (deg j).val) h)]
    (dim : affineDim (locus (fun j ↦ geometric (f j))) = ↑(N-r))
    (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
    (tate : ambientFiniteTate (k := k) N p q) : projectiveFiniteTate deg f h p q card := by
  let e (j : Fin (r+1)) := (deg j).val - 1
  have he : (fun j ↦ e j + 1) = (fun j ↦ (deg j).val) := funext fun j ↦ Nat.sub_add_cancel (pos j)
  intro i hi low
  have low' : i < N-(r+1) := by omega
  let transfers (exponents : Fin (r+1) → ℕ) := ∀ H : ∀ j, (f j).IsHomogeneous (exponents j),
    let proj := projectiveProjection k f exponents H
    let geom := fieldBaseChange (Over.mk proj) (K)
    GeometricallyIntegral proj → ∀ a : ℕ, ∃ E :
      Ext (line (2^(a+1)) (ambient N)) (line (2^(a+1)) (ambient N)) i ≃+
        Ext (line (2^(a+1)) geom) (line (2^(a+1)) geom) i,
      ∀ x, E (constantExtRestriction (ZMod (2^(a+1))) (ambientGeometricFrobenius (k := k) N p q) i x) =
        constantExtRestriction (ZMod (2^(a+1))) (geometricFrobeniusBaseChange (Over.mk proj) (K) p q card) i (E x)
  have transport : transfers (fun j ↦ e j+1) := fun H _ a ↦
    geometricFibre_frobenius_restriction f e H inputs dim p q card a i low'
  have comparison := (he ▸ transport : transfers (fun j ↦ (deg j).val)) h inferInstance
  by_cases first : i = 1
  · subst i
    have := projectiveSpace_firstConstantExt («K» := Alg k) N (by omega)
    exact (comparison 0).choose.surjective.subsingleton
  have data := tate i (by omega) (by omega)
  split_ifs at data ⊢ with parity
  · refine ⟨fun a ↦ ?_, fun a x ↦ ?_⟩
    · obtain ⟨E, _⟩ := comparison a
      exact (data.1 a).map fun C ↦ E.symm.trans C
    · obtain ⟨E, comm⟩ := comparison a
      obtain ⟨z, rfl⟩ := E.surjective x
      rw [← comm, data.2, map_nsmul]
  · let a := data
    exact (comparison 0).choose.surjective.subsingleton

end DimensionGrowth.Marmon
