/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenStalk
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily

/-! The six nonopposite Segre rows of the eight-variable endpoint estimates from
`Claim.nonsplitOrthogonality` applied to the original open endpoint, in the joint displacement and
frequency space. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

theorem trilinear_openEndpointRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (a : ℕ) :
    ∃ (p b : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
      ∀ (E : Endpoint k 8 4 4) (H : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4),
      SegreEndpointGeometry M → E.H=M.outputs → (∀ i,M.outputs i=geometric (H.outputs i)) →
      E.G=geometric H.residual → E.normalOpen={x | M.mapValue x≠0} →
      complexity E.openSet a → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) segreNonoppositeTable b C := by
  classical
  let A := base.withGeometricRanks ι
  obtain ⟨B,inputs⟩ := endpointTwists_inputs twoEndpointGeometry 4 4
  obtain ⟨b,p,layers⟩ := trilinear_nonoppositeFourierLayers A false fourier B
  obtain ⟨r,C,pos,estimate⟩ := nonzeroOutput_pairBound_at_stalk base ι orth a
  let J := Option (Fin 5 × Fin 13)
  let number (s : J) : Fin 6 := s.elim 0 (fun z ↦ segreLayerRow z.1 z.2)
  let R := segreNonoppositeRow ∘ number
  let d := 17+b
  refine ⟨max p r,16+Fintype.card J*(16+d)+Fintype.card J,C,pos,?_⟩
  intro k _ _ high E H M geo forms outputDefs residual mask size op ψ nt
  let T := nonzeroOutputPairTwists H M
  let L := normalPair_twistFrame E.frame
  have power : T.size B := (inputs k H M outputDefs).1
  have output z x : T.D z x=segreEndpointCoefficients M (front (n:=4) z) x :=
    (twist_output_value (algebraMap k (Alg k)) H M z x).trans
      (congrArg (fun v ↦ Fin.append (back x 1 • v) (front x)) (funext fun i ↦ congrArg (eval _) (outputDefs i).symm))
  have geometry := layers k ((le_max_left ..).trans_lt high) M T ψ geo (fun _ ↦ rfl) output nt power (fun _ ↦ rfl)
  let S (s : J) : Set (Vec (Alg k) (8+8)) := s.elim Set.univ
    (fun z ↦ L ⁻¹' segreStalkLayer A T ψ z.1 z.2)
  have cx (s : J) : complexity (S s) d := by
    rcases s with _ | ⟨e,i⟩
    · let whole : Chart (Alg k) 16 := ⟨[],[]⟩
      exact ⟨by dsimp [d];omega,[whole],by simp [d];omega,by simp [whole,Chart.bounded],by simp [S,whole,Chart.carrier]⟩
    · exact (complexity_linearPullback L.toLinearMap (geometry e i).1).enlarge (by dsimp [d];omega)
  have cod (s : J) : codimAtLeast (S s) (R s).2 := by
    rcases s with _ | ⟨e,i⟩
    · exact Or.inr ⟨by decide,by simp [S,R,number,segreNonoppositeRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage L.toLinearMap L.surjective (geometry e i).2
  let G (y : Vec k (8+8)) := E.original ψ (front y) (back y) true
  have cap (s : J) : (R s).2≤16 := (by decide : ∀ j : Fin 6,(segreNonoppositeRow j).2≤16) (number s)
  have one : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ); exact_mod_cast Fintype.card_pos (α:=k)
  have point (y : Vec k (8+8)) : ∃ s,geomGrid (S s) y ∧ ‖G y‖≤C*residueSize k^(R s).1 := by
    let Y := L (extendVec (algebraMap k (Alg k)) y)
    let z := front (n:=8) Y
    let X := T.domain z
    have same : Fin.append (extendVec (algebraMap k (Alg k)) (front (n:=8) y))
        (extendVec (algebraMap k (Alg k)) (back (m:=8) y))=extendVec (algebraMap k (Alg k)) y :=
      @Fin.append_castAdd_natAdd 8 8 (Alg k) (extendVec (algebraMap k (Alg k)) y)
    have atDim (e : ℕ) (dim : dimAtMost X e) : ∃ i≤2*e,
        (i=0 ∨ A.rank T.family ψ Y i≠0) ∧ ‖G y‖≤C*residueSize k^((4:ℝ)-2+(i:ℝ)/2) := by
      have test := estimate k ((le_max_right ..).trans_lt high) 8 4 4 E H M forms outputDefs residual mask size op ψ nt
        (front y) (back y) e
      dsimp only at test
      rw [same] at test
      exact test dim
    have low (bd : ‖G y‖≤C*residueSize k^((4:ℝ)-2+(0:ℝ)/2)) : ∃ s,geomGrid (S s) y ∧ ‖G y‖≤C*residueSize k^(R s).1 := by
      refine ⟨none,Set.mem_univ _,bd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one ?_) pos.le)⟩
      norm_num [R,number,segreNonoppositeRow]
    rcases geo.dimension (front (n:=4) z) (back (m:=4) z) with empty | ⟨e,dim,small⟩
    · obtain ⟨i,le,_,bound⟩ := atDim 0 (Or.inl empty)
      obtain rfl : i=0 := by omega
      exact low (by simpa only [Nat.cast_zero] using bound)
    have e4 : e≤4 := by exact_mod_cast small
    obtain ⟨i,le,active,bound⟩ := atDim e (dimAtMost_of_affineDim_le X dim.le)
    rcases active with rfl | nz
    · exact low (by simpa only [Nat.cast_zero] using bound)
    let ee : Fin 5 := ⟨e,by omega⟩
    let ii : Fin 13 := ⟨i,by omega⟩
    refine ⟨some (ee,ii),?_,bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one ?_) pos.le)⟩
    · change affineDim X=e ∧ A.rank T.family ψ (Fin.append (front (n:=8) Y) (back (m:=8) Y)) i≠0
      exact ⟨dim,Fin.append_castAdd_natAdd.symm ▸ nz⟩
    · change (4:ℝ)-2+(i:ℝ)/2 ≤ (7+((max 3 (min (2*e) i)-3:ℕ):ℝ))/2
      rw [min_eq_right le,Nat.cast_sub (le_max_left ..)]
      have bigger : (i:ℝ)≤((max 3 i:ℕ):ℝ) := by exact_mod_cast le_max_right 3 i
      push_cast at bigger ⊢
      linarith
  obtain ⟨U,sets,pointwise⟩ := rows_of_finiteSupports R S G C cap cx cod point
  refine ⟨U,?_,?_⟩
  · intro w hw
    obtain ⟨j,rfl⟩ := (finiteSupportTable_mem segreNonoppositeRow w).mp hw
    let i : Fin 13 := ⟨3+j.val,by have := j.isLt;omega⟩
    have active : segreLayerRow 4 i=j := by apply Fin.ext; dsimp [segreLayerRow,i];have := j.isLt;omega
    exact sets _ ((finiteSupportTable_mem R _).mpr ⟨some (4,i),congrArg segreNonoppositeRow active⟩)
  · intro y
    obtain ⟨w,hw,mem,val⟩ := pointwise y
    obtain ⟨s,rfl⟩ := (finiteSupportTable_mem R w).mp hw
    exact ⟨_,(finiteSupportTable_mem segreNonoppositeRow _).mpr ⟨number s,rfl⟩,mem,val⟩

end DimensionGrowth
