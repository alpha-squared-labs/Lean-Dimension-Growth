/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneChartSelectorBaseChange
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalScalarCoordinateRing
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior

/-! The entire canonical cut on a constructible support commutes with
pullback along open maps of affine spaces, including affine-space projections.
This is a functorial statement for all coefficient diagrams. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Topology
namespace DimensionGrowth.EndpointOrthogonality
open Deligne BettiPhaseGraph CurveMarkedIdeal EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def schemeSupportExterior {X : Scheme.{0}} (W : Set X) : X.Opens :=
  ⟨(closure W)ᶜ,isClosed_closure.isOpen_compl⟩

/-- The nested relative-interior construction on the actual space of primes. -/
def schemeSupportCut {X : Scheme.{0}} (W : Set X) : ℕ → OpenClosedCut X
  | 0 => .discard
  | d+1 => .branch (schemeSupportExterior W) .discard (.branch (schemeSupportExterior (closure W \ W)) .retain
      (schemeSupportCut (W ∩ closure (closure W \ W)) d))

/-- Openness commutes with the closures of every successive boundary. -/
theorem schemeSupportCut_pull {X Y : Scheme.{0}} (g : Y ⟶ X) (opn : IsOpenMap g)
    (W : Set X) (d : ℕ) : (schemeSupportCut W d).pull g=schemeSupportCut (g ⁻¹' W) d := by
  have ext (U : Set X) : g ⁻¹ᵁ schemeSupportExterior U=schemeSupportExterior (g ⁻¹' U) := by
    apply TopologicalSpace.Opens.ext
    change g ⁻¹' (closure U)ᶜ = (closure (g ⁻¹' U))ᶜ
    rw [Set.preimage_compl,opn.preimage_closure_eq_closure_preimage g.continuous]
  induction d generalizing W with
  | zero => rfl
  | succ d ih =>
    simp only [schemeSupportCut,OpenClosedCut.pull,ext,ih,Set.preimage_inter,Set.preimage_sdiff,
      opn.preimage_closure_eq_closure_preimage g.continuous]

variable {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
local notation "A" n:arg => Spec (.of (Poly K n))
local notation "cl" S:arg => zeroLocus K (vanishingIdeal K S)

/-- The intrinsic construction on all primes is the tree used by the project's
actual canonical selector at every depth. -/
theorem canonicalSupportCut_eq_scheme (S : Set (Vec K n)) (W : Set (A n)) (cons : IsConstructible W)
    (pts : ∀ x : Vec K n, parameterPoint (aeval x) ∈ W ↔ x ∈ S) (d : ℕ) :
    canonicalSupportCut K S d = schemeSupportCut W d := by
  have ext (T : Set (Vec K n)) (V : Set (A n)) (cv : IsConstructible V)
      (v : ∀ x : Vec K n, parameterPoint (aeval x) ∈ V ↔ x ∈ T) :
      supportExterior K T=schemeSupportExterior V := by
    apply TopologicalSpace.Opens.ext
    exact (supportExterior_set T).trans (congrArg Set.compl (closure_of_coordinates V cv T v).symm)
  have closed (V : Set (A n)) : IsConstructible (closure V) :=
    ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible isClosed_closure.isOpen_compl).of_compl
  induction d generalizing S W with
  | zero => rfl
  | succ d ih =>
    let B := closure W \ W
    have cB : IsConstructible B := (closed W).sdiff cons
    have ptsB (x : Vec K n) : parameterPoint (aeval x) ∈ B ↔ x ∈ (cl S) \ S := by
      change (_ ∈ closure W ∧ _ ∉ W) ↔ _
      rw [closure_of_coordinates W cons S pts]
      exact Iff.and Iff.rfl (not_congr (pts x))
    have ptsR (x : Vec K n) : parameterPoint (aeval x) ∈ W ∩ closure B ↔ x ∈ supportRemainder S := by
      change (_ ∈ W ∧ _ ∈ closure B) ↔ _
      rw [closure_of_coordinates B cB _ ptsB,pts]
      rfl
    exact congrArg₂ (fun O T ↦ OpenClosedCut.branch O .discard T) (ext S W cons pts)
      (congrArg₂ (fun O T ↦ OpenClosedCut.branch O .retain T) (ext _ B cB ptsB)
        (ih _ _ (cons.inter (closed B)) ptsR))

/-- A polynomial coordinate map which is open on primes, including the free
projection, pulls back the actual canonical cut of an arbitrary constructible
support, with no conditions on its boundary. -/
theorem canonicalSupportCut_pull_of_open (S : Set (Vec K n)) (T : Set (Vec K m))
    (g : (A m) ⟶ (A n)) (opn : IsOpenMap g) (W : Set (A n)) (cons : IsConstructible W)
    (points : ∀ x : Vec K n,parameterPoint (aeval x) ∈ W ↔ x ∈ S)
    (fibres : ∀ y : Vec K m,g (parameterPoint (aeval y)) ∈ W ↔ y ∈ T) (d : ℕ) :
    (canonicalSupportCut K S d).pull g=canonicalSupportCut K T d := by
  rw [canonicalSupportCut_eq_scheme S W cons points,schemeSupportCut_pull g opn,
    canonicalSupportCut_eq_scheme T (g ⁻¹' W) (g.isConstructible_preimage cons) fibres]

end DimensionGrowth.EndpointOrthogonality
