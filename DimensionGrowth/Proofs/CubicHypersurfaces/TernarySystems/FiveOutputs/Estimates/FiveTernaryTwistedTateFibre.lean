/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierAdicStalk
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerPurity
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticTateStalk

/-! The tensor product of the actual character stalk with the dual of the
coefficient-extended elliptic Tate module. The two factors use one geometric
point and the same automorphism. On closed fibres its trace is the original
summand and all its geometric Frobenius eigenvalues have weight one. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve
open scoped Classical TensorProduct WeierstrassCurve
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist

variable {k F Ω : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
  [Field F] [Algebra k F] [Field Ω] [IsSepClosed Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  (t : F) (f : Ring m d e →+* F)
  (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom (algebraMap k F) t)

local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f
local notation "L" => additiveCharacterSheaf m d e ι ψ
abbrev characterFibre := ((Φ).sheafFiber (A := ModuleCat Coeff)).obj L

def lineTrivialization : characterFibre (Ω := Ω) m d e ι ψ f ≃ₗ[Coeff] Coeff := by
  let φ := (algebraMap F Ω).comp f
  let r := parameter m d e
  let roots := exists_root k Ω (φ r)
  have base (a : k) : f (algebraMap k (Ring m d e) a) = algebraMap k F a := by
    rw [IsScalarTower.algebraMap_apply k k[X] (Ring m d e), ← C_eq_algebraMap]
    simpa only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C] using DFunLike.congr_fun over (C a)
  exact characterStalkEvaluation r (characterCover_etale m d e).1 (twoAdicLift ι ψ)
    φ (geometricBase_compatible f base) ⟨roots.choose,roots.choose_spec⟩

variable [DecidableEq Ω]
local notation "W" => QuarticDoubleCover.curve (fixedSquareDoubleCover (algebraMap k F m)
  (algebraMap k F d) (algebraMap k F e) t)
local notation "V" => Module.Dual Coeff (Coeff ⊗[ℤ_[2]] twoAdicTate
  (WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W⁄Ω))))
local notation "ρ" => Representation.dual (extendIntegral (pointTateAction (E := Ω) W))
local notation "X" => characterFibre (Ω := Ω) m d e ι ψ f

def twistedFibreEquiv : X ⊗[Coeff] V ≃ₗ[Coeff] V :=
  (TensorProduct.congr (lineTrivialization (Ω := Ω) m d e ι ψ t f over) (LinearEquiv.refl Coeff V)).trans
    (TensorProduct.lid Coeff V)

/-- The first operator is induced by a morphism of geometric points of
the small étale site. The second acts on the dual of the integral tower. -/
def twistedFibreAction (g : Ω ≃ₐ[F] Ω) : Module.End Coeff (X ⊗[Coeff] V) :=
  TensorProduct.map ((AffineEtaleStalk.pointMap f g).sheafFiber.app L).hom (ρ g)

theorem twistedFibre_intertwines {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t)
    (g : Ω ≃ₐ[F] Ω) (w : X ⊗[Coeff] V) :
    twistedFibreEquiv m d e ι ψ t f over (twistedFibreAction m d e ι ψ t f g w) =
      coefficientTwist ρ (character (twoAdicLift ι ψ) root) g (twistedFibreEquiv m d e ι ψ t f over w) := by
  let l := lineTrivialization (Ω := Ω) m d e ι ψ t f over
  let χ := character (twoAdicLift ι ψ) root
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v =>
    change l (((AffineEtaleStalk.pointMap f g).sheafFiber.app L) x) • ρ g v =
      (χ g : Coeff) • ρ g (l x • v)
    rw [additiveCharacterSheaf_galois m d e ι ψ t f over root, map_smul, map_smul, smul_smul]
    rfl

variable [Fintype F] [Algebra.IsAlgebraic F Ω]

include over in
theorem twistedFibre_closedTraceAndWeight (odd : ringChar F ≠ 2) :
    let Fr := twistedFibreAction m d e ι ψ t f (arithmeticFrobenius F Ω)⁻¹
    ι (LinearMap.trace Coeff _ Fr) = ψ (Algebra.trace k F t) * ((W).frobeniusTrace : ℂ) ∧
      ∀ μ, Module.End.HasEigenvalue Fr μ → TauCeti.IsIotaPure ι (Fintype.card F) 1 μ := by
  intro Fr
  have : (W).IsElliptic := (factors_iff m d e _ _).mp ⟨f,over⟩
  let h := twistedFibreEquiv (Ω := Ω) m d e ι ψ t f over
  let A := closedFibreFrobenius (E := Ω) W ι ψ t
  have intertwine (w) : h (Fr w) = A (h w) :=
    twistedFibre_intertwines m d e ι ψ t f over (exists_root k Ω (algebraMap F Ω t)).choose_spec _ w
  have conj : h.conj Fr = A := LinearMap.ext fun v ↦
    (intertwine (h.symm v)).trans (congrArg A (h.apply_symm_apply v))
  obtain ⟨trace, weight⟩ := closedFibre_trace_and_weight (E := Ω) W ⟨rfl,rfl⟩ odd ι ψ t
  refine ⟨?_, fun μ hm ↦ ?_⟩
  · rw [← LinearMap.trace_conj' Fr h, conj]
    exact trace
  · obtain ⟨w, hw, nz⟩ := hm.exists_hasEigenvector
    apply weight μ
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := h w)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun eq ↦ nz (h.injective (eq.trans h.map_zero.symm))⟩
    rw [← intertwine, Module.End.mem_eigenspace_iff.mp hw, map_smul]

end DimensionGrowth.FixedSquareEllipticOpen
