/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase

/-! The nonopposite-scalar rows of the count for six base-free quaternary quadrics. Finite output
fibres bound every centre-and-scalar fibre by dimension two. The
parameters with a two-dimensional fibre have codimension at least two
by the dimension of the entire endpoint incidence. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A linear quotient of the original displacement and frequency space
records the translated normal displacement and the output frequency. -/
theorem normalPair_parameterProjection {k : Type} [Field k] {n f t : ℕ}
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) :
    ∃ P : Vec k (n+n) →ₗ[k] Vec k (t+f), Function.Surjective P ∧
      ∀ z, P z = Fin.append (e (front z)).2 (normalCovector e (back z)) := by
  let A := (LinearMap.snd k (Vec k f) (Vec k t)).comp e.toLinearMap
  let B := (LinearMap.fst k (Vec k f) (Vec k t)).comp (endpointDualCoordinates e).toLinearMap
  let L := (splitEndpointCoordinates k t f).symm.toLinearMap.comp
    ((A.prodMap B).comp (splitEndpointCoordinates k n n).toLinearMap)
  refine ⟨L,?_,fun _ ↦ rfl⟩
  intro y
  obtain ⟨h,hh⟩ := e.surjective (0,front y)
  obtain ⟨l,hl⟩ := (endpointDualCoordinates e).surjective (back y,0)
  refine ⟨Fin.append h l,?_⟩
  change Fin.append (A (front (Fin.append h l))) (B (back (Fin.append h l)))=y
  rw [show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l)]
  exact (congrArg₂ (fun (p : Vec k t) (v : Vec k f) ↦ Fin.append p v)
    (congrArg Prod.snd hh) (congrArg Prod.fst hl)).trans Fin.append_castAdd_natAdd

/-- Counting the whole geometric endpoint fibre bounds the actual
two-scalar sum with its factor q⁻², also at either zero endpoint. -/
theorem normalPair_dimension_bound (t f : ℕ) (enough : 2≤f) :
    ∃ C : ℝ, 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (n : ℕ) (F : Poly k n)
      (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (M : NormalForms (Alg k) t f)
      (H : Vec k t → Vec k f) (G : Vec k t → k),
      (∀ x, extendVec (algebraMap k (Alg k)) (H x) = M.mapValue (extendVec (algebraMap k (Alg k)) x)) →
      (∀ a x, eval (e.symm (a,x)) F = dot a (H x)+G x) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ (h l : Vec k n) (d : ℕ),
      let ι := algebraMap k (Alg k)
      dimAtMost (fullEndpointFiber M (extendVec ι (e h).2) (extendVec ι (normalCovector e l))) d →
      ‖scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l‖ ≤
        C*residueSize k^(f-2+d) := by
  let b := (t+f)+(t+2)+(f+5)+1
  obtain ⟨C,bound⟩ := finiteFieldConstructible_count b (t+2)
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  intro k _ _ n F e M H G output form ψ nontriv h l d ι dim
  let p := extendVec ι (e h).2
  let v := extendVec ι (normalCovector e l)
  let S := fullEndpointFiber M p v
  have cx : complexity S b := by
    have c := (fullEndpointFamily_complexity M).fibre (Fin.append p v)
    rw [fullEndpointFamily_fibre] at c
    rwa [show front (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (Fin.append p v)=v from funext (Fin.append_right p v)] at c
  obtain ⟨g,formula⟩ := normalPair_orthogonality F e M H G output form ψ nontriv h l
  let q := residueSize k
  have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have scaled : q⁻¹^2*q^f = q^(f-2) := by
    conv_lhs => rw [show f=(f-2)+2 by omega,pow_add]
    field_simp
  rw [formula,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  change q⁻¹^2*q^f*‖phaseSum ψ {z | geomGrid S z} g‖ ≤ _
  rw [scaled]
  have count := (endpointPhaseSum_le_card ψ {z | geomGrid S z} g).trans (bound k S d cx dim).2
  calc
    _ ≤ q^(f-2)*(C*q^d) := mul_le_mul_of_nonneg_left count (pow_nonneg pos.le _)
    _ = C*q^(f-2+d) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg pos.le _)

/-- In a residue-field frame, the two nonopposite rows have
(amplitude exponent, codimension) equal to (5,0) and (6,2). The
strata are on the original twenty coordinates. -/
theorem baseFreeSix_nonopposite_fitsFifth :
    ∃ (C : ℝ) (b : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 10)
      (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (M : NormalForms (Alg k) 4 6)
      (H : Vec k 4 → Vec k 6) (G : Vec k 4 → k), M.base=∅ →
      (∀ x, extendVec (algebraMap k (Alg k)) (H x) = M.mapValue (extendVec (algebraMap k (Alg k)) x)) →
      (∀ a x, eval (e.symm (a,x)) F = dot a (H x)+G x) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      fitsFifth (fun z : Vec k (10+10) ↦
        scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) C b := by
  classical
  obtain ⟨C,pos,bound⟩ := normalPair_dimension_bound 4 6 (by decide)
  obtain ⟨a,strata⟩ := fullEndpointStratum_complexity 6 2
  let b := 21+a
  refine ⟨C,20+Fintype.card Bool*(20+b)+Fintype.card Bool,pos,?_⟩
  intro k _ _ F e M H G free output form ψ nontriv
  let K := Alg k
  let ι := algebraMap k K
  obtain ⟨L,onto,value⟩ := normalPair_parameterProjection e
  let P := (L.toMatrix'.map ι).mulVecLin
  have sur : Function.Surjective P := geometricQuotient_surjective L onto
  have ker : finrank K P.ker=10 := by
    have rk := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
    omega
  let T := fullEndpointStratum M 2
  have thin : dimAtMost T 8 := dimAtMost_subset
    (fun z hz ↦ (show affineDim (fullEndpointFiber M (front z) (back z))=2 from hz.2).ge)
    (quaternaryFullEndpoints_largeFibres_dimension M)
  let U : Bool → Set (Vec K 20) | false => Set.univ | true => P ⁻¹' T
  let row : Bool → ℝ × ℕ | false => (5,0) | true => (6,2)
  apply fitsFifth_of_finiteSupports (n:=10) (b:=b) row U _ C
  · intro i; cases i <;> norm_num [row]
  · intro i; cases i <;> decide
  · intro i; cases i with
    | false =>
      let whole : Chart K 20 := ⟨[],[]⟩
      exact ⟨by omega,[whole],by simp only [List.length_singleton]; omega,
        by simp [whole,Chart.bounded],by simp [whole,Chart.carrier,U]⟩
    | true => exact (complexity_linearPullback P (strata K M)).enlarge (by omega)
  · intro i; cases i with
    | false => exact Or.inr ⟨by decide,by simp [U,row,affineDim_univ]⟩
    | true =>
      apply Or.inr
      refine ⟨by decide,?_⟩
      change affineDim (P ⁻¹' T)≤(18:WithBot ℕ∞)
      rw [affineDim_surjection_preimage P sur,ker]
      exact (add_le_add_left (affineDim_le_of_dimAtMost thin) _).trans_eq (by norm_num)
  · intro z
    let p := extendVec ι (e (front z)).2
    let v := extendVec ι (normalCovector e (back z))
    let S := fullEndpointFiber M p v
    have estimate := bound k 10 F e M H G output form ψ nontriv (front z) (back z)
    have cap : dimAtMost S 2 := quadraticEndpointEquation_dimension M p v (d:=0)
      (fun y ↦ affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (M.baseFree_fibre_finite free y))) _
      fun _ hz ↦ ⟨hz.2,right_ne_zero_of_mul hz.1⟩
    by_cases small : dimAtMost S 1
    · exact ⟨false,Set.mem_univ _,by simpa [row,Real.rpow_natCast] using estimate 1 small⟩
    · have exactDim : S.Nonempty ∧ affineDim S=2 := by
        rcases cap with empty | ⟨s,hs,le⟩
        · exact (small (Or.inl empty)).elim
        · have two : s=2 := by
            by_contra ne
            exact small (Or.inr ⟨s,hs,by omega⟩)
          exact ⟨Set.ne_empty_iff_nonempty.mp (fun empty ↦ small (Or.inl empty)),by simpa [two] using hs⟩
      have pv : P (extendVec ι z)=extendVec ι (Fin.append (e (front z)).2 (normalCovector e (back z))) :=
        (geometricQuotient_extendVec L z).trans (congrArg (extendVec ι) (value z))
      have head : front (P (extendVec ι z))=p := by rw [pv]; funext i; simp [p,front,extendVec]
      have tail : back (P (extendVec ι z))=v := by rw [pv]; funext i; simp [v,back,extendVec]
      refine ⟨true,?_,by simpa [row,Real.rpow_natCast] using estimate 2 cap⟩
      change (fullEndpointFiber M (front (P (extendVec ι z))) (back (P (extendVec ι z)))).Nonempty ∧
        affineDim (fullEndpointFiber M (front (P (extendVec ι z))) (back (P (extendVec ι z))))=2
      rw [head,tail]
      exact exactDim

end DimensionGrowth
