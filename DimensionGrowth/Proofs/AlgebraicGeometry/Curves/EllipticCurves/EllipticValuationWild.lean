/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticWildInertia
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierLowerGroups
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Graded
import TauCeti.Algebra.GroupWithZero.Range

/-! The wild inertia test on the valuation rings of finite Galois
extensions. For a chosen prolongation of a geometric place, restrict
it to each finite level and normalize its value group to the integers.
The common preimage of the first lower groups acts trivially on T₂. -/

@[expose] public noncomputable section
open scoped Classical WithZero
namespace DimensionGrowth.EllipticArtinSchreier

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem faithful_decomposition (A : ValuationSubring E) :
    FaithfulSMul (A.decompositionSubgroup F) A where
  eq_of_smul_eq_smul := by
    intro g h eq
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    have good {z : E} (hz : z ∈ A) : g.val z = h.val z :=
      congrArg Subtype.val (eq (⟨z,hz⟩ : A))
    rcases A.mem_or_inv_mem x with hx | hx
    · exact good hx
    · exact inv_injective (by simpa only [map_inv₀] using good hx)

/-- The first lower group is a p-group for a discrete valuation of residue
characteristic p, including in mixed characteristic. -/
theorem lowerOne_isPGroup_of_residueChar {p : ℕ} [Fact p.Prime]
    [FiniteDimensional F E] (w : Valuation E ℤᵐ⁰) (normalized : Function.Surjective w)
    [CharP (IsLocalRing.ResidueField w.valuationSubring) p] :
    IsPGroup p (ArtinSchreierInfinity.lowerGroup F w 1) := by
  let A := w.valuationSubring
  let G := A.decompositionSubgroup F
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective normalized
  have : IsDiscreteValuationRing A := w.valuationSubring_isDiscreteValuationRing
  have : FaithfulSMul G A := faithful_decomposition A
  have group := TauCeti.IsLocalRing.isPGroup_ramificationGroup G A p (i:=1) (by decide)
  rw [TauCeti.IsLocalRing.ramificationGroup_def] at group
  exact group.map G.subtype

/-- The equal-characteristic form for function fields. -/
theorem lowerOne_isPGroup {p : ℕ} [hp : Fact p.Prime] [CharP E p]
    [FiniteDimensional F E] (w : Valuation E ℤᵐ⁰) (normalized : Function.Surjective w) :
    IsPGroup p (ArtinSchreierInfinity.lowerGroup F w 1) := by
  let A := w.valuationSubring
  have charA : (p:A) = 0 := Subtype.ext (CharP.cast_eq_zero E p)
  have : CharP (IsLocalRing.ResidueField A) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    simpa only [map_natCast,map_zero] using congrArg (IsLocalRing.residue A) charA)
  exact lowerOne_isPGroup_of_residueChar w normalized

abbrev FieldLevel (K : Type) [Field K] :=
  FiniteGaloisIntermediateField (RatFunc K) (GenericPoint K)

/-- Finite-level definition of the absolute wild subgroup at a
prolongation: on every finite Galois field it belongs to the inertia
group for the square of the maximal ideal. -/
def wildAtValuations {K : Type} [Field K] (w : ∀ L : FieldLevel K, Valuation L ℤᵐ⁰) :
    Subgroup (GeometricGroup K) :=
  ⨅ L : FieldLevel K, (ArtinSchreierInfinity.lowerGroup (RatFunc K) (w L) 1).comap
    (AlgEquiv.restrictNormalHom L)

/-- For the true finite-level wild subgroup this conclusion has no
pro-p hypothesis. It holds for all choices of normalized finite-level
places, including all restrictions of one prolongation. -/
theorem wildAtValuations_fixesTate {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (large : 3 < p) (W : WeierstrassCurve (RatFunc K)) (w : ∀ L : FieldLevel K, Valuation L ℤᵐ⁰)
    (normalized : ∀ L, Function.Surjective (w L)) (g : GeometricGroup K) (wild : g ∈ wildAtValuations w) :
    curveTateAction W g = 1 := by
  apply finitePImages_fixesTate large
  intro L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  exact ⟨_,lowerOne_isPGroup (F:=RatFunc K) (w L) (normalized L),(Subgroup.mem_iInf.mp wild) L⟩

end DimensionGrowth.EllipticArtinSchreier
