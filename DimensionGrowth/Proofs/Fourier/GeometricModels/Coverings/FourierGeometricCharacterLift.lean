/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteSwan
public import Mathlib.NumberTheory.Padics.Complex
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.FinitePointKernel
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-! Lifting a finite coefficient character on the given open curve to
algebraic two-adic coefficients, with the same generic ramification. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
open ArtinSchreierInfinity EllipticArtinSchreier EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Identify the multiplicative group of the residue coefficients with a group
of roots of unity of the same order in the algebraic closure of the two-adics. -/
theorem exists_finiteFieldUnits_padicAlgClTwo (S : Type) [Field S] [Finite S] :
    ∃ ι : Sˣ →* (PadicAlgCl 2)ˣ, Function.Injective ι := by
  let n := Nat.card Sˣ
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  have card := HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl 2) n
  let e : Sˣ ≃* rootsOfUnity n (PadicAlgCl 2) := mulEquivOfCyclicCardEq card.symm
  exact ⟨(rootsOfUnity n _).subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩

variable (K S : Type) [Field K] [Field S] [Finite S] [CharP S 2]
  {U : Scheme.{0}} [IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
local instance : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ inferInstance
local notation "x₀" => curveGeometricGenericPoint K j
local notation "π" => curveModelGenericRestriction K j (𝟙 U)

/-- Lift the character to the fundamental group at the geometric generic point
used in marked geometric GOS. Its restriction through the identity base change
has exactly the original kernel as a subgroup of the coordinate Galois group. -/
theorem exists_geometricCharacterLift (χ : GeometricGroup K →* Sˣ)
    (A : GenericCurveLocalSystem K j (characterLine χ)) :
    ∃ (ι : Sˣ →* (PadicAlgCl 2)ˣ) (ψ : EtaleFundamentalGroup U ((x₀).map (𝟙 U)) →* (PadicAlgCl 2)ˣ),
      Function.Injective ι ∧ Continuous ψ ∧ ψ.comp (π).toMonoidHom = ι.comp χ ∧
        (ψ.comp (π).toMonoidHom).ker = χ.ker := by
  obtain ⟨ι,injective⟩ := exists_finiteFieldUnits_padicAlgClTwo S
  have same := MonoidHom.ker_comp_of_injective χ ι injective
  obtain ⟨kernel,opens⟩ := (genericCurveLocalSystem_iff K j (characterLine χ)).mp ⟨A⟩
  have op : IsOpen (χ.ker : Set (GeometricGroup K)) := by
    have eq : (χ.ker : Set _) = {g | (characterLine χ) g (1 : S) = 1} := by
      ext g
      change χ g = 1 ↔ (χ g : S) * 1 = 1
      rw [mul_one]
      exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Units.ext (by simpa only [Units.val_one] using h)⟩
    rw [eq]
    exact opens 1
  have desc : (π).toMonoidHom.ker ≤ (ι.comp χ).ker := by
    rw [same]
    intro g hg
    have inj := injective_etaleFundamentalGroupMap_of_isIso (𝟙 U) (x₀)
    have hg' : (curveGenericMonodromy K j) g = 1 :=
      inj ((show etaleFundamentalGroupMap (𝟙 U) (x₀) ((curveGenericMonodromy K j) g) = 1 from hg).trans
        (map_one _).symm)
    have fixed := LinearMap.congr_fun (kernel hg') (1 : S)
    apply Units.ext
    change (χ g : S) * 1 = 1 at fixed
    simpa only [mul_one, Units.val_one] using fixed
  have onto : Function.Surjective (π) :=
    (surjective_etaleFundamentalGroupMap_of_isIso (𝟙 U) (x₀)).comp (curveGenericMonodromy_surjective K j)
  obtain ⟨inv,rightInv⟩ := onto.hasRightInverse
  let ψ := (π).toMonoidHom.liftOfRightInverse inv rightInv ⟨ι.comp χ,desc⟩
  have factor : ψ.comp (π).toMonoidHom = ι.comp χ :=
    (π).toMonoidHom.liftOfRightInverse_comp inv rightInv ⟨ι.comp χ,desc⟩
  have := t2Space_etaleFundamentalGroup U ((x₀).map (𝟙 U))
  have quotient := Topology.IsQuotientMap.of_surjective_continuous onto (π).continuous
  refine ⟨ι,ψ,injective,quotient.continuous_iff.mpr ?_,factor,factor ▸ same⟩
  change Continuous (ψ.comp (π).toMonoidHom)
  rw [factor]
  apply (ι.comp χ).continuous_of_isOpen_ker
  rwa [same]

variable {F Ω R T : Type} [Field F] [Field Ω] [Algebra F Ω] [Field R] [Field T]

/-- The rank-one Swan integrand at each upper group only tests membership in
the kernel, even if the two characters have different coefficient fields. -/
theorem characterLine_swan_of_ker_eq (χ : Gal(Ω/F) →* Rˣ) (ψ : Gal(Ω/F) →* Tˣ)
    (same : χ.ker = ψ.ker) (O : ValuationSubring Ω) :
    coefficientSwan O (characterLine χ) = coefficientSwan O (characterLine ψ) := by
  classical
  simp only [coefficientSwan, characterLine_fixedCodim, same]

/-- Triviality on the positive upper ramification groups is preserved by the lift. -/
theorem characterLine_tame_iff_of_ker_eq (χ : Gal(Ω/F) →* Rˣ) (ψ : Gal(Ω/F) →* Tˣ)
    (same : χ.ker = ψ.ker) (O : ValuationSubring Ω) :
    (∀ t : ℝ, 0 < t → upperAt F O t ≤ χ.ker) ↔
      ∀ t : ℝ, 0 < t → upperAt F O t ≤ ψ.ker := by rw [same]

end DimensionGrowth.Fourier
