/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueChartFamily
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds

/-! A geometric polynomial on an arbitrary constructible mask is a
marked fibre of a bounded family defined over the original field. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {k : Type} [Field k] {n : ℕ}

private def chartUnionPhase {p : ℕ} (parts : List (Chart k (p+n))) (P : Poly k (p+n)) : Phase k p n where
  domain z := {x | ∃ D ∈ parts, (∀ q ∈ D.equations, eval (Fin.append z x) (geometric q) = 0) ∧
    ∀ q ∈ D.inequations, eval (Fin.append z x) (geometric q) ≠ 0}
  value z x := eval (Fin.append z x) (geometric P)

private theorem chartUnionPhase_desc {p : ℕ} (parts : List (Chart k (p+n))) (P : Poly k (p+n)) :
    (chartUnionPhase parts P).definedOver := by
  intro σ z x
  have val (q : Poly k (p+n)) : eval (Fin.append (extendVec σ.toRingHom z) (extendVec σ.toRingHom x))
      (geometric q) = σ (eval (Fin.append z x) (geometric q)) := by
    rw [←mapAppend,eval_geometric_conjugate]
  simp only [chartUnionPhase,Set.mem_ofPred_eq,val,map_eq_zero,map_one,ne_eq,and_self,implies_true]

private theorem chartUnionPhase_size {p : ℕ} (parts : List (Chart k (p+n))) (P : Poly k (p+n)) :
    ∃ b, (chartUnionPhase parts P).bounded b := by
  classical
  let A := chartUnionPhase (p:=p) (n:=n) parts P
  let charts := parts.map fun D ↦ (⟨D.equations.map geometric,D.inequations.map geometric⟩ : Chart (Alg k) (p+n))
  let W := joint A.domain
  let b := (p+n)+charts.length+charts.toFinset.sup (fun D ↦ D.exists_bound.choose)
  have unpack (y : Vec (Alg k) (p+n)) : Fin.append (front (m:=p) (n:=n) y) (back y) = y := Fin.append_castAdd_natAdd
  have cx : complexity W b := by
    refine ⟨by dsimp [b]; omega,charts,by dsimp [b]; omega,?_,?_⟩
    · intro D hD
      have le : D.exists_bound.choose ≤ b :=
        (Finset.le_sup (f:=fun D : Chart (Alg k) (p+n) ↦ D.exists_bound.choose) (List.mem_toFinset.mpr hD)).trans
          (Nat.le_add_left ..)
      exact ⟨D.exists_bound.choose_spec.1.trans le,fun q hq ↦ (D.exists_bound.choose_spec.2 q hq).trans le⟩
    · ext y
      change (∃ D ∈ parts, (∀ q ∈ D.equations, eval (Fin.append (front y) (back y)) (geometric q) = 0) ∧
        ∀ q ∈ D.inequations, eval (Fin.append (front y) (back y)) (geometric q) ≠ 0) ↔ _
      simp [charts,Chart.carrier,unpack]
  obtain ⟨B,graphs⟩ := polynomialGraph_complexity (p+n) b (geometric P).totalDegree
  have v : (fun y ↦ A.value (front y) (back y)) = (fun y ↦ eval y (geometric P)) := funext fun y ↦
    congrArg (fun a ↦ eval a (geometric P)) (unpack y)
  have one : (fun _ : Vec (Alg k) (p+n) ↦ (1:Alg k)) = (fun y ↦ eval y 1) := by simp
  refine ⟨max b B,?_⟩
  change complexity W _ ∧ complexity (functionGraph W (fun y ↦ A.value (front y) (back y))) _ ∧
    complexity (functionGraph W (fun _ ↦ 1)) _ ∧ regOn W (fun y ↦ A.value (front y) (back y)) ∧
    regOn W (fun _ ↦ 1) ∧ ∀ _ ∈ W, (1:Alg k) ≠ 0
  rw [v,one]
  exact ⟨cx.enlarge (le_max_left ..),(graphs _ _ _ cx le_rfl).enlarge (le_max_right ..),
    (graphs _ _ 1 cx (by simp)).enlarge (le_max_right ..),polynomialRegOn W _,polynomialRegOn W _,fun _ _ ↦ one_ne_zero⟩

/-- Lift all equations, inequations and the additive polynomial using
the same geometric parameter. Both the mask and polynomial agree at every
geometric point of its fibre, with the original base field and character. -/
theorem geometricPolynomialPhase_markedFamily (S : Set (Vec (Alg k) n)) (P : Poly (Alg k) n)
    (cx : ∃ b, complexity S b) : ∃ (p : ℕ) (A : Phase k p n) (z : Vec (Alg k) p),
      A.definedOver ∧ (∃ b, A.bounded b) ∧ A.geometricFibre z = geometricPolynomialPhase S P := by
  classical
  obtain ⟨_,_,parts,_,_,mask⟩ := cx
  let polys := insert P (parts.toFinset.biUnion fun D ↦ (D.equations ++ D.inequations).toFinset)
  let coeffs := polys.biUnion fun q ↦ q.coeffs
  let idx := Fintype.equivFin coeffs
  let z : Vec (Alg k) (Fintype.card coeffs) := fun i ↦ (idx.symm i).val
  let K := parameterResidueField z
  have lifts (q : Poly (Alg k) n) (hq : q ∈ polys) : ∃ Q : Poly k (Fintype.card coeffs+n),
      ∀ x, eval (Fin.append z x) (geometric Q) = eval x q := by
    have belong : q ∈ Set.range (MvPolynomial.map (σ:=Fin n) K.val.toRingHom) := by
      apply mem_range_map_iff_coeffs_subset.mpr
      intro a ha
      let i : coeffs := ⟨a,Finset.mem_biUnion.mpr ⟨q,hq,ha⟩⟩
      exact ⟨residueParameter z (idx i),congrArg Subtype.val (idx.symm_apply_apply i)⟩
    obtain ⟨qK,eq⟩ := belong
    exact ⟨parameterPolynomial z qK,fun x ↦ (parameterPolynomial_eval z qK x).trans
      ((eval₂_eq_eval_map ..).trans (congrArg (eval x) eq))⟩
  let lift (q : Poly (Alg k) n) := if h : q ∈ polys then (lifts q h).choose else 0
  have read (q) (hq : q ∈ polys) (x) : eval (Fin.append z x) (geometric (lift q)) = eval x q := by
    simpa only [lift,dite_eq_left hq] using (lifts q hq).choose_spec x
  let D' (D : Chart (Alg k) n) : Chart k (Fintype.card coeffs+n) :=
    ⟨D.equations.map lift,D.inequations.map lift⟩
  let A := chartUnionPhase (p:=Fintype.card coeffs) (n:=n) (parts.map D') (lift P)
  refine ⟨_,A,z,chartUnionPhase_desc _ _,chartUnionPhase_size _ _,?_⟩
  have member (D : Chart (Alg k) n) (hd : D ∈ parts) (q) (hq : q ∈ D.equations ++ D.inequations) : q ∈ polys :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨D,List.mem_toFinset.mpr hd,List.mem_toFinset.mpr hq⟩)
  have domain : A.domain z = S := by
    rw [mask]
    ext x
    change (∃ T ∈ parts.map D', (∀ q ∈ T.equations, eval (Fin.append z x) (geometric q) = 0) ∧
      ∀ q ∈ T.inequations, eval (Fin.append z x) (geometric q) ≠ 0) ↔ _
    have cell (D : Chart (Alg k) n) (hd : D ∈ parts) :
        ((∀ q ∈ (D' D).equations, eval (Fin.append z x) (geometric q) = 0) ∧
        ∀ q ∈ (D' D).inequations, eval (Fin.append z x) (geometric q) ≠ 0) ↔ x ∈ D.carrier := by
      simp only [D',List.forall_mem_map,Chart.carrier,Set.mem_ofPred_eq]
      exact and_congr (forall₂_congr fun q hq ↦ (congrArg (· = 0)
        (read q (member D hd q (List.mem_append_left _ hq)) x)).to_iff)
        (forall₂_congr fun q hq ↦ (congrArg (· ≠ 0) (read q (member D hd q (List.mem_append_right _ hq)) x)).to_iff)
    constructor
    · rintro ⟨T,ht,hit⟩
      obtain ⟨D,hd,rfl⟩ := List.mem_map.mp ht
      exact ⟨D,hd,(cell D hd).mp hit⟩
    · rintro ⟨D,hd,hit⟩
      exact ⟨D' D,List.mem_map.mpr ⟨D,hd,rfl⟩,(cell D hd).mpr hit⟩
  simp only [Phase.geometricFibre,geometricPolynomialPhase,Phase.mk.injEq]
  exact ⟨funext fun _ ↦ domain,funext fun _ ↦ funext (read P (Finset.mem_insert_self ..)),rfl⟩

end DimensionGrowth.EndpointOrthogonality
