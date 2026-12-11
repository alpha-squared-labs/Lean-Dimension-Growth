/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOrdinaryRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineQuadricRankTwoLevels
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTraceRows
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows

/-! The complete nonopposite table of `Claim.singleLineSurfaceImage` for the rank-two mixed
quadric, with all displacement and frequency pairs restored. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineOrdinaryRuling
open ExceptionalFour

private theorem capRows {k : Type} [Field k] [Fintype k] {b : ℕ} {c A : ℝ} {G : Vec k (8+8) → ℂ}
    (old : rows G segreNonoppositeTable b A) (bound : ∀ y,‖G y‖≤c*residueSize k^(5:ℕ)) :
    rows G [(7/2,0),(4,2),(9/2,4),(5,6)] (16+6*(16+b)+6) (max A c) := by
  classical
  obtain ⟨S,size,points⟩ := old
  let index (i : Fin 6) : Fin 4 := ⟨min i.val 3,by omega⟩
  let R := traceRow ∘ index
  let U (i : Fin 6) := S (segreNonoppositeRow i)
  have data (i : Fin 6) := size (segreNonoppositeRow i) ((finiteSupportTable_mem _ _).mpr ⟨i,rfl⟩)
  have cover (y : Vec k (8+8)) : ∃ i,geomGrid (U i) y ∧ ‖G y‖≤max A c*residueSize k^(R i).1 := by
    obtain ⟨a,ha,hy,cap⟩ := points y
    obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp ha
    refine ⟨i,hy,?_⟩
    by_cases small : i.val≤3
    · have eq : R i=segreNonoppositeRow i := by apply congrArg segreNonoppositeRow;apply Fin.ext;exact min_eq_left small
      rw [eq]
      exact cap.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have eq : index i=3 := Fin.ext (min_eq_right (by omega))
      have price : (R i).1=5 := by simp [R,eq,traceRow,segreNonoppositeRow];norm_num
      rw [price,←Real.rpow_natCast (n:=5)] at *
      exact (bound y).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have cod (i : Fin 6) := codim_subset Set.Subset.rfl (data i).2
    (show (R i).2≤(segreNonoppositeRow i).2 from (by decide : ∀ j : Fin 6,(R j).2≤(segreNonoppositeRow j).2) i)
  obtain ⟨Y,geo,all⟩ := rows_of_finiteSupports R U G (max A c)
    (fun i ↦ (by decide : ∀ i : Fin 6,(R i).2≤16) i) (fun i ↦ (data i).1) cod cover
  rw [←traceTable_values]
  refine ⟨Y,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact geo _ ((finiteSupportTable_mem R _).mpr ⟨i.castLE (by decide),congrArg traceRow (Fin.ext (min_eq_left (by have := i.isLt;change i.val≤3;omega)))⟩)
  · intro y
    obtain ⟨a,ha,hy,h⟩ := all y
    obtain ⟨i,rfl⟩ := (finiteSupportTable_mem R _).mp ha
    exact ⟨_,List.mem_ofFn.mpr ⟨index i,rfl⟩,hy,h⟩

/-- The four nonopposite rows on the original finite field, for *all*
frequencies and displacements of a four-output single-line quadric
whose nonzero output fibres have dimension at most one. -/
theorem quadricLevels_originalRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (C : ℝ) (d p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 8) (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4)) (H : NormalForms k 4 4)
        (M : NormalForms (Alg k) 4 4), (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      SquareProjection M → singleLine M.base → (∀ y≠0,affineDim (M.fiber y)≤1) → ∀ ψ : AddChar k ℂ,ψ≠1 →
      rows (fun u : Vec k (8+8) ↦ scalarPiece ψ F {x | H.mapValue (e x).2≠0}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front u) (back u)) [(7/2,0),(4,2),(9/2,4),(5,6)] d C := by
  obtain ⟨s,inputs⟩ := endpointTwists_inputs twoEndpointGeometry 4 4
  obtain ⟨c,cp,all⟩ := topTwist_trivialBound s
  obtain ⟨a,b,p,ap,full⟩ := trilinear_nonoppositeTraceRows A fourier trace betti
  refine ⟨max a c,16+(16+6*(16+b)+6),max p 3,ap.trans_le (le_max_left ..),?_⟩
  intro k _ _ high F e H M defn form B line levels ψ nt
  have char : 3<ringChar k := (le_max_right ..).trans_lt high
  have nz (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:Alg k)≠0 := by
    have n : (j:k)≠0 := fun eq ↦ (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((CharP.cast_eq_zero_iff k (ringChar k) j).mp eq))
    simpa only [map_natCast] using (map_ne_zero (algebraMap k (Alg k))).mpr n
  let _ : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  have geo := B.endpointGeometry (by simpa using nz 3 (by decide) (by decide)) line levels
  have raw := full k ((le_max_left ..).trans_lt high) H M defn geo ψ nt
  let T := endpointTwists H M
  obtain ⟨size,_⟩ := inputs k H M defn
  let q := residueSize k
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have capped := capRows raw (c:=c) (fun y ↦ by
    let z : Vec k 8 := front y
    let w : Vec k 8 := back y
    let z' := extendVec (algebraMap k (Alg k)) z
    have term : ‖twoEndpointTrace H M ψ z w‖≤c*q^3 := by
      rw [←endpointTwists_trace H M ψ z w]
      rcases (quaternaryEndpoints_singleLine M line levels (front (n:=4) z') (back (m:=4) z')).1 with empty|⟨j,dim,cap⟩
      · rw [polynomialTwists_trace T rfl]
        change ‖phaseSum ψ {x | geomGrid (T.domain z') x} _‖≤_
        rw [show T.domain z'=∅ from empty]
        simp [phaseSum,geomGrid]
        positivity
      · have le : (j:ℤ)≤3 := cap
        exact (all k _ _ _ T ψ size rfl z w j dim).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) cp.le)
    calc ‖(Fintype.card k:ℂ)^2*twoEndpointTrace H M ψ z w‖=q^2*‖twoEndpointTrace H M ψ z w‖ := by simp [q,residueSize]
         _ ≤ q^2*(c*q^3) := by gcongr
         _ = c*q^5 := by ring)
  let L := normalPair_twistFrame e
  apply rows_linearPullback_of_norm_le L.toLinearMap L.surjective capped
  intro u
  let z := Fin.append (e (front u)).2 (normalCovector e (back u))
  let w := Fin.append (e (front u)).1 (tangentCovector e (back u))
  rw [maskedEndpointPair_trace F e H M defn form ψ nt,show L.toLinearMap u=Fin.append z w from normalPair_twistFrame_apply e u,
    show front (n:=8) (Fin.append z w)=z from funext (Fin.append_left z w),
    show back (m:=8) (Fin.append z w)=w from funext (Fin.append_right z w)]
  let q' := (Fintype.card k:ℝ)
  have qp : q'≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  change q'⁻¹^2*q'^4*‖twoEndpointTrace H M ψ z w‖≤q'^2*‖twoEndpointTrace H M ψ z w‖
  exact le_of_eq (congrArg (·*‖twoEndpointTrace H M ψ z w‖) (by field_simp : q'⁻¹^2*q'^4=q'^2))

/-- In the rank-two normal form of the single-line count with surface image every nonzero level
satisfies the required bound automatically. The displayed table is for
the full nonopposite scalar piece, including the zero displacement. -/
theorem quadricRankTwo_originalRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (C : ℝ) (d p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 8) (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4)) (H : NormalForms k 4 4)
        (M : NormalForms (Alg k) 4 4), (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      RankTwoModel M → ∀ ψ : AddChar k ℂ,ψ≠1 →
      rows (fun u : Vec k (8+8) ↦ scalarPiece ψ F {x | H.mapValue (e x).2≠0}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front u) (back u)) [(7/2,0),(4,2),(9/2,4),(5,6)] d C := by
  obtain ⟨c,b,p,pos,all⟩ := quadricLevels_originalRows A fourier trace betti
  exact ⟨c,b,p,pos,fun k _ _ high F e H M eq form D ↦ all k high F e H M eq form D.projection D.singleLine D.nonzeroLevels⟩

end DimensionGrowth.SingleLineOrdinaryRuling
