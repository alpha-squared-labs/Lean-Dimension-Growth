/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSignedGraph
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseCompactModule
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseCompactModule
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSource
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseCompactExcision

/-! Every original bounded phase has the actual compact rank of its
signed joint graph, uniformly in the choice of the common realization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped ZeroObject
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable {k : Type} [Field k] [Fintype k] {p n b : ℕ}
local notation "Ω" => Alg k

private theorem coordinateModule_congr {G H : Set (Vec (Alg k) (n+2))} (eq : G = H)
    (c : ∃ d, complexity G d) (d : ∃ e, complexity H e) (nz : ∀ x ∈ G, eval x (coordinate 1) ≠ 0)
    (nz' : ∀ x ∈ H, eval x (coordinate 1) ≠ 0)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    geometricWeightedPolynomialCompactModule G (coordinate 0) (coordinate 1) c nz odd ι ψ i =
      geometricWeightedPolynomialCompactModule H (coordinate 0) (coordinate 1) d nz' odd ι ψ i := by
  subst H
  rfl

private theorem nullaryGraphRank (A : Phase k 0 n) (size : A.bounded b) (odd : ringChar k ≠ 2)
    (seed : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ 0 i =
      Module.finrank Coeff (BettiPhaseGraph.compactModule A size odd ι ψ i) := by
  classical
  let S := A.domain 0
  let G := graph S (A.value 0) (A.unit 0)
  let cx := Phase.nullaryDomain_constructible size
  have cg : ∃ c, complexity G c := ⟨_, complexity_nullary A size⟩
  by_cases non : S.Nonempty
  · by_cases reps : ∃ P Q, represents P S (A.value 0) ∧ represents Q S (A.unit 0)
    · obtain ⟨P,Q,hP,hQ⟩ := reps
      have eq : graph S (fun x ↦ eval x P) (fun x ↦ eval x Q) = G := by
        ext y
        change (front y ∈ S ∧ back (m := n) y = ![eval (front y) P,eval (front y) Q]) ↔
          (front y ∈ S ∧ back (m := n) y = ![A.value 0 (front y),A.unit 0 (front y)])
        apply and_congr_right
        intro hy
        rw [hP _ hy,hQ _ hy]
      have nz (x : Vec Ω n) (hx : x ∈ S) : eval x Q ≠ 0 := by
        have yes := unit_nonzero A size _ (section_mem S (A.value 0) (A.unit 0) x hx)
        change eval _ (X _) ≠ 0 at yes
        rw [eval_X] at yes
        rw [hQ x hx]
        change Fin.append x ![A.value 0 x,A.unit 0 x] ((1 : Fin 2).natAdd n) ≠ 0 at yes
        rwa [Fin.append_right] at yes
      have graphIso := constructibleWeightedGraphIso S P Q cx (eq.symm ▸ cg) nz non odd ι ψ i
      have rank := graphIso.toLinearEquiv.finrank_eq
      unfold BettiPhaseGraph.compactModule
      exact (ranks_of_representatives (seed.withBettiGraphRanks ι) ι A 0 P Q hP hQ cx nz odd ψ i).trans
        (rank.trans (congrArg (fun T : ModuleCat.{0} Coeff ↦ Module.finrank Coeff T)
          (coordinateModule_congr eq _ _ _ _ odd ι ψ i)))
    · exact ranks_without_representatives seed ι A size odd ψ i non reps
  · have empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp non
    have low : affineDim (A.domain 0) ≤ 1 := by
      change affineDim S ≤ _
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    have gone : ¬ G.Nonempty := fun h ↦ non ⟨front h.choose,h.choose_spec.1⟩
    have one : ∀ x ∈ G, eval x (coordinate (k := k) (n := n) 1) = 1 := fun x hx ↦ (gone ⟨x,hx⟩).elim
    rw [geometricRanks_low _ ι A ψ 0 i low,geometricOpenRanks_empty _ ι A ψ 0 i empty]
    change 0 = Module.finrank Coeff (geometricWeightedPolynomialCompactModule G _ _ cg _ odd ι ψ i)
    rw [geometricWeightedPolynomialCompactModule,dite_eq_left one, geometricPolynomialCompactModule,dite_eq_right gone]
    have : Subsingleton ↑(0 : ModuleCat.{0} Coeff) := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    exact Module.finrank_zero_of_subsingleton.symm

/-- All rank overrides, including locally defined regular functions, agree
with the compact graph module. This also includes the empty fibre. -/
theorem boundedPhase_graphRank (A : Phase k p n) (size : A.bounded b) (odd : ringChar k ≠ 2)
    (seed : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) :
    ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ z i =
      Module.finrank Coeff (BettiPhaseGraph.compactModule (A.geometricFibre z) (A.geometricFibre_bounded size z) odd ι ψ i) :=
  (geometricRanks_fibre (seed.withBettiGraphRanks ι) ι k p n A ψ z i).trans
    (nullaryGraphRank (A.geometricFibre z) (A.geometricFibre_bounded size z) odd seed ι ψ i)

private theorem openCompact_finite {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
    (M : OpenPhaseModel S v) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Module.Finite Coeff (M.compactModule ι ψ i) := by
  let N : ConstructiblePhaseModel (k := k) S v := {
    inhabitedDomain := M.inhabitedDomain
    locus := (M.locus : Set (Spec (.of (fourierComponentRing S))))
    constructible := (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible M.locus.isOpen
    membership := M.membership
    phase := M.phase
    evaluation_eq := M.evaluation_eq }
  have op : IsOpen N.locus := M.locus.isOpen
  let C := fourierConstructibleCompactification (vanishingIdeal Ω S) N.interiorOpen
  obtain ⟨lo,hi⟩ := N.geometricOpenModels_agree op EndpointOrthogonality.properCurveBaseChange C odd ι ψ i
  let := N.compactModule_finite odd ι ψ i
  rw [Subsingleton.elim M (N.toOpenPhaseModel op)]
  exact Module.Finite.equiv (hi.some ≪≫ lo.some.symm).toLinearEquiv

/-- The specified original module is finite in every branch of the rank
definition, prior to any comparison by dimension. -/
theorem originalPhaseCompactModule_finite (A : Phase k p n) (size : A.bounded b) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) :
    Module.Finite Coeff (originalPhaseCompactModule A size odd ι ψ z i) := by
  classical
  let finite : ModuleCat.{0} Coeff → Prop := fun M ↦ Module.Finite Coeff M
  change finite (originalPhaseCompactModule A size odd ι ψ z i)
  unfold originalPhaseCompactModule
  dsimp only
  split
  · rename_i high
    exact high.2.2.some.compactModule_finite odd ι ψ i
  · split
    · split
      · rename_i op
        exact openCompact_finite op.2.some odd ι ψ i
      · split
        · rename_i sign
          exact sign.2.2.1.some.signCompactModule_finite sign.2.2.2.some sign.1.2 odd ι ψ i
        · exact weightedPolynomialCompact_finite _ _ _ _ _ odd ι ψ i
    · exact inferInstanceAs (Module.Finite Coeff PUnit)

/-- The two actual finite-dimensional compact groups are isomorphic.
In polynomial coordinates the previous graph comparison already gives an
isomorphism of the full cut coefficient diagrams. -/
theorem originalPhaseCompactModule_graphIso (A : Phase k p n) (size : A.bounded b) (odd : ringChar k ≠ 2)
    (seed : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) :
    Nonempty (originalPhaseCompactModule A size odd ι ψ z i ≅
      BettiPhaseGraph.compactModule (A.geometricFibre z) (A.geometricFibre_bounded size z) odd ι ψ i) := by
  let := originalPhaseCompactModule_finite A size odd ι ψ z i
  let : Module.Finite Coeff (BettiPhaseGraph.compactModule (A.geometricFibre z)
      (A.geometricFibre_bounded size z) odd ι ψ i) := weightedPolynomialCompact_finite _ _ _ _ _ odd ι ψ i
  exact ⟨(LinearEquiv.ofFinrankEq _ _ ((originalPhaseCompactModule_finrank A size odd ι ψ z i seed).trans
    (boundedPhase_graphRank A size odd seed ι ψ z i))).toModuleIso⟩

end DimensionGrowth.Fourier
