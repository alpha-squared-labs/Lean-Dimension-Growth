/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoTop
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.FiniteCoefficientExactSequence

/-! The short exact coefficient sequences on the compactification of the
smooth parameter line. On the interior the stalks are free of rank two
over the finite group rings. All the boundary stalks are zero. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
  (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
local notation "Λ" => Integral k
local notation "F" n => compactIntegralSheaf (k := k) m d e C n
local notation "D" n => torsionTwistedDual m d e n k
set_option quotPrecheck false in
local notation "G" n:arg => (extensionByZero C.j (Level k n)).obj (D n)
local notation "P" => geometricStalks C.Xbar Λ

/-- The compact coefficient reduction on sheaves over the integral ring. -/
def compactIntegralSheafStep (n : ℕ) : (F (n+1)) ⟶ (F n) :=
  restrictTriangleMap (reduce k n.le_succ)
    (extendCoefficientMap C.j _ (torsionTwistedDualReduction k m d e n))
    (modPow k (n+1)) (modPow k n) (reduce_comp_modPow k n.le_succ)

instance compactIntegralSheafStep_epi (n : ℕ) : Epi (compactIntegralSheafStep (k := k) m d e C n) := by
  let v := extendCoefficientMap C.j (reduce k n.le_succ) (torsionTwistedDualReduction k m d e n)
  have : Epi v := quotientSheafMap_epi _ (reduce_surjective k n.le_succ) v
  exact restrictTriangleMap_epi _ v _ _ _

/-- Composite of the adjacent compact coefficient maps down to modulus two. -/
def compactReductionToTwo (n : ℕ) : (F (n+1)) ⟶ (F 1) :=
  match n with
  | 0 => 𝟙 _
  | j+1 => compactIntegralSheafStep m d e C (j+1) ≫ compactReductionToTwo j

private theorem reductionToTwo_epi (n : ℕ) : Epi (compactReductionToTwo (k := k) m d e C n) := by
  induction n with
  | zero => exact inferInstanceAs (Epi (𝟙 (F 1)))
  | succ j ih =>
    change Epi (compactIntegralSheafStep (k := k) m d e C (j+1) ≫ compactReductionToTwo m d e C j)
    infer_instance

private def levelCoefficients (n : ℕ) : Level k n ≃+ (Multiplicative k → ZMod (2^n)) :=
  MonoidAlgebra.coeffAddEquiv.trans
    (Finsupp.linearEquivFunOnFinite (ZMod (2^n)) (ZMod (2^n)) (Multiplicative k)).toAddEquiv

private def rankTwoCoordinates (n : ℕ) {M : ModuleCat.{0} (Level k n)}
    (b : Module.Basis (Fin 2) (Level k n) M) :
    M ≃+ ((Fin 2 × Multiplicative k) → ZMod (2^n)) := by
  let c := levelCoefficients (k := k) n
  let a := b.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight (fun _ : Fin 2 ↦ c))
  exact { toEquiv := a.toEquiv.trans (Equiv.curry _ _ _).symm
          map_add' := fun x y ↦ funext fun i ↦ congrFun (congrFun (a.map_add x y) i.1) i.2 }

/-- One index set at each point gives ordinary cyclic coordinates at
every precision, including the empty index set off the open. -/
private theorem compactStalkCoordinates (x : C.Xbar) :
    ∃ (ι : Type) (_ : Finite ι), ∀ n, Nonempty ((P x).obj (F n) ≃+ (ι → ZMod (2^n))) := by
  let s := geometricPoint x
  let Φ := Scheme.pointSmallEtale s
  by_cases inside : s default ∈ Set.range C.j
  · let p := liftPointToOpen C.j s inside
    refine ⟨Fin 2 × Multiplicative k,inferInstance,fun n ↦ ?_⟩
    let restriction := ((Φ.sheafFiberCompIso (ModuleCat.restrictScalars.{0} (modPow k n))).app (G n))
    let interior := pointStalkOfEq (liftPointToOpen_fac C.j s inside).symm (G n) ≪≫
      (extensionByZero_interiorStalk C.j p).app (D n)
    obtain ⟨b⟩ := rankTwo_fibre_basis (Scheme.pointSmallEtale p) (torsionTwistedDual_rankTwo m d e n k)
    exact ⟨restriction.toLinearEquiv.toAddEquiv.trans
      (interior.toLinearEquiv.toAddEquiv.trans (rankTwoCoordinates n b))⟩
  · refine ⟨PEmpty,inferInstance,fun n ↦ ?_⟩
    let restriction := ((Φ.sheafFiberCompIso (ModuleCat.restrictScalars.{0} (modPow k n))).app (G n))
    have zero : Subsingleton ↑((Φ.sheafFiber (A := ModuleCat.{0} (Level k n))).obj (G n)) := ModuleCat.isZero_iff_subsingleton.mp
      (extensionByZero_geometricBoundary C.j (D n) s inside)
    have : Subsingleton ↑((Φ.sheafFiber ⋙ ModuleCat.restrictScalars (modPow k n)).obj (G n)) := zero
    have : Subsingleton ((P x).obj (F n)) := restriction.toLinearEquiv.injective.subsingleton
    exact ⟨(LinearEquiv.ofSubsingleton (R := ℤ) _ _).toAddEquiv⟩

/-- Multiplication by `2^n` descends through the actual reduction to
modulo two. Its image is the kernel of reduction to precision `n`. -/
theorem compactCoefficient_shortExact (n : ℕ) :
    ∃ (i : (F 1) ⟶ (F (n+1))) (z : i ≫ compactIntegralSheafStep m d e C n = 0),
      compactReductionToTwo m d e C n ≫ i = (2^n : ℕ) • 𝟙 (F (n+1)) ∧
      (ShortComplex.mk i (compactIntegralSheafStep m d e C n) z).ShortExact := by
  let q := compactReductionToTwo (k := k) m d e C n
  let r := compactIntegralSheafStep (k := k) m d e C n
  have : Epi q := reductionToTwo_epi m d e C n
  have : ∀ x, (P x).Additive := fun x ↦ (P x).additive_of_preserves_binary_products
  apply FiniteCoefficientQuotients.exists_shortExact_of_reductions (P) geometricStalks_conservative q r (2^n) 2
  · intro t
    exact (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((P t).map q)))
  · intro t
    exact (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((P t).map r)))
  · intro t
    obtain ⟨ι,h,b⟩ := compactStalkCoordinates (k := k) m d e C t
    let coord (j v : ℕ) := Nonempty ((P t).obj (F j) ≃+ (ι → ZMod v))
    exact ⟨ι,h,Eq.mp (congrArg (coord 1) (pow_one (2:ℕ))) (b 1),
      Eq.mp (congrArg (coord (n+1)) (pow_succ (2:ℕ) n)) (b (n+1)), b n⟩

theorem compactModTwoFiltration_proved : CompactModTwoFiltration (k := k) m d e C := by
  intro n _
  obtain ⟨i,z,_,h⟩ := compactCoefficient_shortExact (k := k) m d e C n
  exact ⟨i,_,z,shortExact_underlyingAbelian _ h⟩

open EllipticArtinSchreier in
/-- Vanishing at the specified character from top-class detection at a
single finite precision on the given compactification. -/
theorem compactSecond_zero_of_modTwo (f : FixedSquareEllipticOpen.Ring m d e →+* RatFunc K)
    (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) =
      eval₂RingHom (algebraMap K (RatFunc K)) RatFunc.X)
    {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (large : 3 < p) (nt : ψ ≠ 1) (detect : TopDualDetectionAt (k := k) m d e C 1) :
    IsZero (specializedCompactCohomology k m d e C ι ψ 2) :=
  compactSecond_zero_of_modTwoDetection m d e C f over root ι ψ large nt detect
    (compactModTwoFiltration_proved m d e C)

end DimensionGrowth.FixedSquareEllipticOpen
