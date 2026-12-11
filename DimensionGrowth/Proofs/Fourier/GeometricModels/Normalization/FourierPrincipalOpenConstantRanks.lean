/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedReferenceLissity
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSource

/-! Bounded signed fibre ranks depend only on the original support and
the two restricted functions. This gives the original first Fourier clause
for every constant specialization of a principal locally closed family. -/
@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "G" E:arg ι:arg => (EtaleData.withGeometricRanks (EtaleData.withBettiGraphRanks E ι) ι)

/-- The intrinsic graph ranks are unchanged by altering either regular
function outside the original fibre. This applies also when neither
function extends to a polynomial on its affine closure. -/
theorem boundedSignedRanks_congrOn {k : Type} [Field k] [Fintype k] {p q n b c : ℕ}
    (A : Phase k p n) (size : A.bounded b) (z : Vec (Alg k) p)
    (B : Phase k q n) (size' : B.bounded c) (t : Vec (Alg k) q) (dom : A.domain z = B.domain t)
    (val : Set.EqOn (A.value z) (B.value t) (A.domain z)) (wt : Set.EqOn (A.unit z) (B.unit t) (A.domain z))
    (seed : EtaleData) (ι : Coeff →+* ℂ) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (i : ℕ) :
    (G seed ι).rank A ψ z i = (G seed ι).rank B ψ t i := by
  classical
  let X := A.geometricFibre z
  let Y := B.geometricFibre t
  have sz := A.geometricFibre_bounded size z
  have st := B.geometricFibre_bounded size' t
  have transfer (v w : Vec (Alg k) n → Alg k) (same : Set.EqOn v w (A.domain z)) (P : Poly (Alg k) n) :
      represents P (A.domain z) v ↔ represents P (B.domain t) w :=
    ⟨fun h x hx ↦ (h x (dom.symm ▸ hx)).trans (same (dom.symm ▸ hx)),
      fun h x hx ↦ (h x (dom ▸ hx)).trans (same hx).symm⟩
  have transport {m : ℕ} {S T : Set (Vec (Alg k) m)} (eq : S=T) (f h : Poly (Alg k) m)
      (cS : ∃ d,complexity S d) (cT : ∃ d,complexity T d)
      (nS : ∀ x ∈ S,eval x h ≠ 0) (nT : ∀ x ∈ T,eval x h ≠ 0) :
      finrank Coeff (geometricWeightedPolynomialCompactModule S f h cS nS odd ι ψ i) =
        finrank Coeff (geometricWeightedPolynomialCompactModule T f h cT nT odd ι ψ i) := by subst T; rfl
  by_cases reps : ∃ f h,represents f (A.domain z) (A.value z) ∧ represents h (A.domain z) (A.unit z)
  · obtain ⟨f,h,hf,hh⟩ := reps
    have nz (x) (hx : x ∈ A.domain z) : eval x h ≠ 0 := by
      let y := Fin.append z x
      have left : front (n:=n) y = z := funext (Fin.append_left z x)
      have right : back (m:=p) y = x := funext (Fin.append_right z x)
      have inside : y ∈ joint A.domain := by change back y ∈ A.domain (front y); rwa [left,right]
      have nn := size.2.2.2.2.2 y inside
      change A.unit (front y) (back y) ≠ 0 at nn
      rwa [left,right,←hh x hx] at nn
    let seed' := seed.withBettiGraphRanks ι
    have first := ranks_of_representatives seed' ι A z f h hf hh (Phase.nullaryDomain_constructible sz) nz odd ψ i
    have last := ranks_of_representatives seed' ι B t f h ((transfer _ _ val f).mp hf) ((transfer _ _ wt h).mp hh)
      (Phase.nullaryDomain_constructible st) (dom ▸ nz) odd ψ i
    exact first.trans ((transport dom f h _ _ _ _).trans last.symm)
  · have noY : ¬ ∃ f h,represents f (B.domain t) (B.value t) ∧ represents h (B.domain t) (B.unit t) := by
      rintro ⟨f,h,hf,hh⟩
      exact reps ⟨f,h,(transfer _ _ val f).mpr hf,(transfer _ _ wt h).mpr hh⟩
    have pt : (A.domain z).Nonempty := by
      by_contra h
      exact reps ⟨0,0,fun x hx ↦ (h ⟨x,hx⟩).elim,fun x hx ↦ (h ⟨x,hx⟩).elim⟩
    have graphs : graph (A.domain z) (A.value z) (A.unit z) = graph (B.domain t) (B.value t) (B.unit t) := by
      ext x
      change (_ ∈ A.domain z ∧ _ = ![_,_]) ↔ (_ ∈ B.domain t ∧ _ = ![_,_])
      rw [←dom]
      exact and_congr_right fun hx ↦ by rw [val hx,wt hx]
    have first := ranks_without_representatives seed ι X sz odd ψ i pt reps
    have last := ranks_without_representatives seed ι Y st odd ψ i (dom ▸ pt) noY
    exact first.trans ((transport graphs (coordinate 0) (coordinate 1) _ _ _ _).trans last.symm)

/-- One bound works across all odd finite residue fields and all underlying
equation families, localized phases and units when the original coefficient
point is fixed as the external parameter varies. Functions may take
unrelated values outside the fibre. -/
theorem referenceEtale_constantPrincipalOpen_lisseRankCovers (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 →
      ∀ (R : Type) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (J : Ideal (Poly R n))
        (D : Poly R n) [Nontrivial (principalEquationRing J D)] (r w : principalEquationRing J D),
        IsUnit w → ∀ a : R →ₐ[k] Alg k, (∀ z,principalFibreLabels J D r w A z a) → ∀ i,LisseRankCover referenceEtale A ψ i N := by
  classical
  by_cases full : ∃ seed : EtaleData, EtaleObligations (G seed geometricCoefficientEmbedding)
  · obtain ⟨N,all⟩ := (referenceEtale_obligations_of_graph_exists full).perverseFourierInput.1 b
    exact ⟨N,fun k _ _ p n A ψ odd size nt _ _ _ _ _ _ _ _ _ _ _ _ ↦ all k p n A ψ odd size nt⟩
  refine ⟨b+1,?_⟩
  intro k _ _ p n A ψ odd size _ R _ _ _ J D _ r w unit a lab i
  let T : Chart (Alg k) p := ⟨[],[]⟩
  have hb : T.bounded 0 := by simp [T,Chart.bounded]
  have top : T.carrier = Set.univ := by ext x; simp [T,Chart.carrier]
  have lim := size.1.1
  have cx : complexity (Set.univ : Set (Vec (Alg k) p)) (b+1) := top ▸ (Chart.complexity_carrier hb).enlarge (by omega)
  have cert := principalOpen_constantSignedLissity_ofFiniteType J D r w unit geometricCoefficientEmbedding odd a A lab ψ i
  refine ⟨[Set.univ],by simp,fun z ↦ ⟨_,by simp,Set.mem_univ z⟩,?_⟩
  intro U hU
  obtain rfl : U = Set.univ := List.mem_singleton.mp hU
  refine ⟨cx,(referenceEtale_fallback_lisse full A ψ i _).mpr (Or.inr (Or.inl cert)),?_⟩
  intro z _ t _
  obtain ⟨dz,hz⟩ := lab z
  obtain ⟨dt,ht⟩ := lab t
  apply boundedSignedRanks_congrOn A size z A size t (dz.trans dt.symm) _ _ referenceEtaleGraphSeed geometricCoefficientEmbedding odd ψ i
  · intro x hx
    let y : principalEquationPoints J D a.toRingHom := ⟨x,dz ▸ hx⟩
    exact (hz y).1.symm.trans (ht y).1
  · intro x hx
    let y : principalEquationPoints J D a.toRingHom := ⟨x,dz ▸ hx⟩
    exact (hz y).2.symm.trans (ht y).2

end DimensionGrowth.Fourier
