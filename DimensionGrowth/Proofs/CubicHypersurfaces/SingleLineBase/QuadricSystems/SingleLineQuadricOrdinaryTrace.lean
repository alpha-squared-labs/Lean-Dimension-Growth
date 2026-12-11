/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOrdinaryFourier
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourTraceRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourTraceRows
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTraceRows
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! The original finite-field sum on the ordinary independent ruling
of the four-output quadric image. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineOrdinaryRuling.SquareProjection
open ExceptionalFour

def ordinaryPart {k : Type} [Field k] {M : NormalForms (Alg k) 4 4} (B : SquareProjection M)
    (V : Vec k (8+8) → ℂ) (y : Vec k (8+8)) : ℂ :=
  if geomGrid B.ordinaryBase (front (n:=8) y) then V y else 0

set_option maxHeartbeats 950000 in
/-- For any bounded retained subset of the actual endpoint fibre, the
ordinary independent ruling piece of the original finite-field trace has
the four quarter-scale rows, including the multiplier q². -/
theorem ordinaryTraceRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) (B : ℕ) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (M : NormalForms (Alg k) 4 4) (P : SquareProjection M) (T : Twists k 8 6 8) (ψ : AddChar k ℂ),
      (∀ y,T.domain y⊆twoEndpointFiber M (front (n:=4) y) (back (m:=4) y)) →
      (∀ y x,T.D y x=segreEndpointCoefficients M (front (n:=4) y) x) →
      ψ≠1 → T.size B → T.unit=1 →
      rows (P.ordinaryPart (fun y ↦ (Fintype.card k:ℂ)^2*extensionSum T.family (Algebra.ofId k (Alg k)) ψ y))
        traceTable b C := by
  classical
  obtain ⟨b,p,layers⟩ := fourierLayers A fourier B
  obtain ⟨c,cp,all⟩ := topTwist_trivialBound B
  obtain ⟨m,r,cut⟩ := extensionSum_of_geometricRank A trace betti B
  let C := max c (m:ℝ)
  let J := Option (Fin 4 × Fin 13)
  let number : J → Fin 4 := fun s ↦ s.elim 0 (fun z ↦ layerIndex z.1 z.2)
  let R := traceRow ∘ number
  let d := 17+b
  refine ⟨C,16+Fintype.card J*(16+d)+Fintype.card J,max (max p r) 3,cp.trans_le (le_max_left ..),?_⟩
  intro k _ _ high M P T ψ domain output nt size unit
  let ι := algebraMap k (Alg k)
  have char : 3<ringChar k := (le_max_right ..).trans_lt high
  have three : (3:Alg k)≠0 := by
    have h : (3:k)≠0 := fun z ↦ (Nat.not_le.mpr char) (Nat.le_of_dvd (by decide : 0<3) ((CharP.cast_eq_zero_iff k (ringChar k) 3).mp (by simpa using z)))
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr h
  have odd : ringChar k≠2 := ne_of_gt (by omega)
  let : NeZero (2:Alg k) := ⟨by
    have nz : (2:k)≠0 := by
      intro eq
      have div := (ringChar.spec k 2).mp (by simpa using eq)
      exact ne_of_gt (by omega : 2<ringChar k) (le_antisymm (Nat.le_of_dvd (by decide) div) (by omega))
    simpa only [map_ofNat] using (map_ne_zero (f:=algebraMap k (Alg k))).mpr nz⟩
  have localRows := layers k (lt_of_le_of_lt ((le_max_left ..).trans (le_max_left ..)) high)
    M P T ψ domain output nt size unit
  let S : J → Set (Vec (Alg k) (8+8)) := fun s ↦ s.elim Set.univ (fun z ↦ P.stalkLayer A T ψ z.1 z.2)
  have complex : ∀ s,complexity (S s) d := by
    intro s
    rcases s with _|⟨e,i⟩
    · let whole : DimensionGrowth.Chart (Alg k) 16 := ⟨[],[]⟩
      exact ⟨by dsimp [d];omega,[whole],by simp [d];omega,by simp [whole,DimensionGrowth.Chart.bounded],by simp [S,whole,DimensionGrowth.Chart.carrier]⟩
    · exact ((localRows e.castSucc i (by change e.val≤3;have := e.isLt;omega)).1).enlarge (by dsimp [d];omega)
  have dims : ∀ s,codimAtLeast (S s) (R s).2 := by
    intro s
    rcases s with _|⟨e,i⟩
    · exact Or.inr ⟨by decide,by simp [S,R,number,traceRow,segreNonoppositeRow,affineDim_univ]⟩
    · exact (localRows e.castSucc i (by change e.val≤3;have := e.isLt;omega)).2
  have cap : ∀ s,(R s).2≤8+8 := fun s ↦ (by decide : ∀ j : Fin 4,(traceRow j).2≤16) (number s)
  let q := residueSize k
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  let value := P.ordinaryPart (fun y ↦ (Fintype.card k:ℂ)^2*extensionSum T.family (Algebra.ofId k (Alg k)) ψ y)
  have cover (y : Vec k (8+8)) : ∃ s,geomGrid (S s) y ∧ ‖value y‖≤C*q^(R s).1 := by
    let z : Vec k 8 := front y
    let w : Vec k 8 := back y
    let z' := extendVec ι z
    let V := extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)
    by_cases zeroMask : z'∉P.ordinaryBase
    · refine ⟨none,Set.mem_univ _,?_⟩
      rw [show value y=0 from ite_eq_right zeroMask,norm_zero]
      exact mul_nonneg (cp.le.trans (le_max_left ..)) (Real.rpow_nonneg (zero_le_one.trans one) _)
    have hy : z'∈P.ordinaryBase := not_not.mp zeroMask
    have eq : ‖value y‖=q^2*‖V‖ := by
      rw [show V=extensionSum T.family (Algebra.ofId k (Alg k)) ψ y from congrArg (extensionSum T.family (Algebra.ofId k (Alg k)) ψ) (show Fin.append z w=y from Fin.append_castAdd_natAdd)]
      rw [show value y=(Fintype.card k:ℂ)^2*extensionSum T.family (Algebra.ofId k (Alg k)) ψ y from ite_eq_left hy]
      simp [q,residueSize]
    have zero (h : V=0) : ∃ s,geomGrid (S s) y ∧ ‖value y‖≤C*q^(R s).1 := by
      refine ⟨none,Set.mem_univ _,?_⟩
      rw [eq,h,norm_zero,mul_zero]
      exact mul_nonneg (cp.le.trans (le_max_left ..)) (Real.rpow_nonneg (zero_le_one.trans one) _)
    have dimBound := (P.ordinaryGeometry three z' hy _ (domain z')).1
    rcases dimBound with empty|⟨e,dim,le⟩
    · apply zero
      change extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)=0
      rw [polynomialTwists_trace T unit]
      change phaseSum ψ {x | geomGrid (T.domain z') x} _=0
      simp only [empty,phaseSum,geomGrid,Set.notMem_empty,Set.mem_ofPred_eq,ite_false,Finset.sum_const_zero]
    have e_le : (e:ℤ)≤3 := le
    let E : Fin 4 := ⟨e,by omega⟩
    have grade : affineDim (T.domain z')=e := dim
    have graded (i : ℕ) := (trace k 16 6 T.family ψ odd size.2.2.2.2 ⟨B,size.2.2.2.1⟩ nt k
      (Algebra.ofId k (Alg k)) y).1 i
    have estimate := cut k 16 6 T.family ψ (lt_of_le_of_lt ((le_max_right ..).trans (le_max_left ..)) high)
      odd size.2.2.2.2 size.2.2.2.1 nt k (Algebra.ofId k (Alg k)) y
    let I := Finset.univ.filter (fun i : Fin 13 ↦ A.rank T.family ψ (extendVec ι y) i≠0)
    have vanished (i : ℕ) (large : 12 < i) : A.rank T.family ψ (extendVec ι y) i=0 := (graded i).2.2.2 large
    by_cases hit : I.Nonempty
    · let i := I.max' hit
      have inside : i∈I := Finset.max'_mem _ _
      have nz := (Finset.mem_filter.mp inside).2
      have larger (j : ℕ) (h : i.val<j) : A.rank T.family ψ (extendVec ι y) j=0 := by
        by_cases late : 12<j
        · exact vanished j late
        by_contra nj
        let s : Fin 13 := ⟨j,by omega⟩
        exact (not_le_of_gt h) (Finset.le_max' I s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nj⟩))
      refine ⟨some (E,i),?_,?_⟩
      · change (affineDim (T.domain (front (n:=8) (extendVec ι y)))=e ∧
          A.rank T.family ψ (Fin.append (front (n:=8) (extendVec ι y)) (back (m:=8) (extendVec ι y))) i≠0) ∧ _
        exact ⟨⟨grade,Fin.append_castAdd_natAdd.symm ▸ nz⟩,hy⟩
      rw [eq]
      apply segreScaledTrace_bound one (cp.le.trans (le_max_left ..)) E.castSucc i
      · exact (all k _ _ _ T ψ size unit z w e grade).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (zero_le_one.trans one) _))
      · have bound := estimate.1 i larger
        rw [show y=Fin.append z w from Fin.append_castAdd_natAdd.symm] at bound
        exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (zero_le_one.trans one) _))
    · apply zero
      have allZero (j : ℕ) : A.rank T.family ψ (extendVec ι y) j=0 := by
        by_cases late : 12<j
        · exact vanished j late
        by_contra nj
        exact hit ⟨⟨j,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nj⟩⟩
      simpa only [V,show Fin.append z w=y from Fin.append_castAdd_natAdd] using estimate.2 allZero
  obtain ⟨U,cx,pointwise⟩ := rows_of_finiteSupports R S value C cap complex dims cover
  refine ⟨U,?_,?_⟩
  · intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    let i : Fin 13 := ⟨3+j.val,by have := j.isLt;omega⟩
    have active : layerIndex 3 i=j := by apply Fin.ext; dsimp [layerIndex,segreLayerRow,i];have := j.isLt;omega
    exact cx _ ((finiteSupportTable_mem R _).mpr ⟨some (3,i),congrArg traceRow active⟩)
  · intro y
    obtain ⟨a,ha,mem,val⟩ := pointwise y
    obtain ⟨s,rfl⟩ := (finiteSupportTable_mem R a).mp ha
    exact ⟨_,List.mem_ofFn.mpr ⟨number s,rfl⟩,mem,val⟩

end DimensionGrowth.SingleLineOrdinaryRuling.SquareProjection
