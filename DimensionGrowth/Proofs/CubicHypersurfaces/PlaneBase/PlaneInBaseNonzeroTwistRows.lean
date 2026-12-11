/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Local
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal

/-! The count with a plane in the base, nonzero centre. Restriction to the surface stratum is
necessary because `Claim.topDegreeTwists` bounds its exceptional twists at the actual fibre
dimension. Curves, points and empty fibres use the original field grid. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem unitTwist_grid_bound {k : Type} [Field k] [Fintype k] {p n m : ℕ}
    (T : Twists k p n m) (unit : T.unit=1) (ψ : AddChar k ℂ) (u : Vec k (p+m)) :
    let ι := Algebra.ofId k (Alg k)
    let z := extendVec ι.toRingHom u
    ‖extensionSum T.family ι ψ u‖ ≤ ({x : Vec k n | geomGrid (T.domain (front z)) x}.ncard : ℝ) := by
  intro ι z
  let X := {x : Vec k n | geomGrid (T.domain (front z)) x}
  let V (x : Vec k n) := geometricValue ι (T.family.value z (extendVec ι.toRingHom x))
  have inv (x : k) : geometricValue ι (ι x)=x := Function.leftInverse_invFun ι.injective x
  have one : geometricValue ι 1=1 := by simpa only [map_one] using inv 1
  have signed : extensionSum T.family ι ψ u = phaseSum (extendChar (E:=k) ψ) X V := by
    apply Finset.sum_congr rfl
    intro x _
    have single : T.family.unit z (extendVec ι.toRingHom x)=1 := by simp [Twists.family,unit,geometric]
    change (if x∈X then (quadraticChar k (geometricValue ι (T.family.unit z _)):ℂ)*_ else 0) = _
    simp only [single,one,map_one,Int.cast_one,one_mul]
    rfl
  rw [signed]
  exact endpointPhaseSum_le_card _ _ _

/-- For the `Claim.planeInBase` family with at most two-dimensional incidence fibres, the
original residue-field sum is O(q^(3/2)) off a jointly constructible
codimension-two set and O(q²) everywhere. The independent twist space
has at least two coordinates. -/
theorem planeBase_nonzeroTwistRows (top : Claim.topDegreeTwists) (p n m b : ℕ) (two : 2≤m) :
    ∃ (p₀ B : ℕ) (A : ℝ), 0<A ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (T : Twists k p n m) (ψ : AddChar k ℂ), ψ≠1 → T.unit=1 → T.size b → T.finiteFibres →
      (∀ z, dimAtMost (T.domain z) 2) →
      rows (extensionSum T.family (Algebra.ofId k (Alg k)) ψ) [(3/2,0),(2,2)] B A := by
  obtain ⟨d,p₀,C,cp,twists⟩ := top b
  obtain ⟨a,strata⟩ := fibreDimensionStratum_complexity (p+m) n b 2
  obtain ⟨M,count⟩ := finiteFieldConstructible_count b n
  let A := max C M
  let B := max (p+m+1) (d+a+d*a)
  have ap : 0<A := cp.trans_le (le_max_left ..)
  refine ⟨p₀,B,A,ap,?_⟩
  intro k _ _ char T ψ nt unit size finite cap
  obtain ⟨E,cx,cod,save⟩ := twists k char p n m T ψ nt unit size finite 2 (by decide)
  let K := Alg k
  let ι := Algebra.ofId k K
  let W := joint T.family.domain
  have family : complexity W b := size.2.2.2.1.1
  have fibre (v : Vec K (p+m)) : {x | Fin.append v x∈W}=T.domain (front v) := by
    ext x
    change back (Fin.append v x) ∈ T.domain (front (front (Fin.append v x))) ↔ _
    rw [show back (Fin.append v x)=x from funext (Fin.append_right _ _),
      show front (Fin.append v x)=v from funext (Fin.append_left _ _)]
  let surfaces := {v : Vec K (p+m) | (T.domain (front v)).Nonempty ∧ affineDim (T.domain (front v))=↑(2:ℕ)}
  have sc : complexity surfaces a := by simpa only [surfaces,fibre] using strata K W family
  let high := joint E ∩ surfaces
  have hc : complexity high (d+a+d*a) := cx.inter sc
  have he (z : Vec K p) (w : Vec K m) : Fin.append z w∈high ↔
      w∈E z ∧ (T.domain z).Nonempty ∧ affineDim (T.domain z)=↑(2:ℕ) := by
    change (back (Fin.append z w) ∈ E (front (Fin.append z w)) ∧
      (T.domain (front (Fin.append z w))).Nonempty ∧ _) ↔ _
    rw [show back (Fin.append z w)=w from funext (Fin.append_right _ _),
      show front (Fin.append z w)=z from funext (Fin.append_left _ _)]
  have hd : codimAtLeast high 2 := by
    refine Or.inr ⟨by omega,?_⟩
    rw [show p+m-2=p+(m-2) by omega]
    apply affineDim_le_of_dimAtMost
    apply incidence_dimension_over_head (m:=p) (n:=m) (a:=p) (d:=m-2) high hc Set.univ
      (Or.inr ⟨p,affineDim_univ p,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
    intro z
    by_cases on : affineDim (T.domain z)=↑(2:ℕ)
    · apply dimAtMost_subset (T:=E z) (fun w h ↦ ((he z w).mp h).1)
      rcases cod z on with empty|⟨_,le⟩
      · exact Or.inl empty
      · exact dimAtMost_of_affineDim_le _ le
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ on ((he z w).mp hw).2.2)
  let support (r : ℝ × ℕ) : Set (Vec K (p+m)) := if r.2=0 then Set.univ else high
  refine ⟨support,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · let chart : Chart K (p+m) := ⟨[],[]⟩
      have whole : complexity (Set.univ : Set (Vec K (p+m))) (p+m+1) :=
        ⟨by omega,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
      exact ⟨whole.enlarge (le_max_left ..),Or.inr ⟨by omega,by simp [support,affineDim_univ]⟩⟩
    · exact ⟨hc.enlarge (le_max_right ..),hd⟩
  intro u
  let y := extendVec ι.toRingHom u
  let z := front (n:=m) u
  let w := back (m:=p) u
  let q := residueSize k
  have join : Fin.append z w=u := Fin.append_castAdd_natAdd
  have yjoin : Fin.append (extendVec ι.toRingHom z) (extendVec ι.toRingHom w)=y := by
    change Fin.append (front (n:=m) y) (back (m:=p) y)=y
    exact Fin.append_castAdd_natAdd
  have one : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have qp := zero_lt_one.trans_le one
  let X := T.domain (front (n:=m) y)
  let S := ‖extensionSum T.family ι ψ u‖
  have countAt (j : ℕ) (dim : dimAtMost X j) : S≤A*q^j := by
    have cX : complexity X b := by
      change complexity (T.domain (front y)) b
      rw [←fibre y]
      exact family.fibre y
    exact (unitTwist_grid_bound T unit ψ u).trans ((count k X j cX dim).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qp.le _)))
  have ordinary (bound : S≤A*q^(3/2:ℝ)) : ∃ r∈([(3/2,0),(2,2)] : List (ℝ × ℕ)),
      y∈support r ∧ S≤A*q^r.1 := ⟨(3/2,0),by simp,Set.mem_univ _,bound⟩
  by_cases low : dimAtMost X 1
  · apply ordinary
    apply (countAt 1 low).trans
    apply mul_le_mul_of_nonneg_left _ ap.le
    simpa only [pow_one,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤3/2)
  have exactDim : affineDim X=↑(2:ℕ) := by
    rcases cap (front (n:=m) y) with empty|⟨e,eq,le⟩
    · exact (low (Or.inl empty)).elim
    obtain rfl : e=2 := by by_contra ne; exact low (Or.inr ⟨e,eq,by omega⟩)
    exact eq
  have live : X.Nonempty := Set.ne_empty_iff_nonempty.mp fun empty ↦ low (Or.inl empty)
  by_cases exceptional : extendVec ι.toRingHom w∈E (extendVec ι.toRingHom z)
  · refine ⟨(2,2),by simp,?_,?_⟩
    · change y∈high
      rw [←yjoin]
      exact (he _ _).mpr ⟨exceptional,live,exactDim⟩
    · simpa only [Real.rpow_two] using countAt 2 (cap _)
  apply ordinary
  have small := (save z w exactDim).2 exceptional
  rw [join] at small
  have fine : S≤C*q^(3/2:ℝ) := by simpa only [S,q,show ((2:ℕ):ℝ)-1/2=3/2 by norm_num] using small
  exact fine.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg qp.le _))

end DimensionGrowth
