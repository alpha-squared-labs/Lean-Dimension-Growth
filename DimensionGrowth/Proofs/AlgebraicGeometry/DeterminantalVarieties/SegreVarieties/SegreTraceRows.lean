/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! The six quarter-scale bounds for the actual moving Segre trace
on the residue field. The geometric matrix factors need only exist
over its algebraic closure. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem segreScaledTrace_bound {q C A : ℝ} (one : 1≤q) (pos : 0≤C)
    (e : Fin 5) (i : Fin 13) (count : A≤C*q^e.val) (weight : A≤C*q^((i.val:ℝ)/2)) :
    q^2*A≤C*q^(segreNonoppositeRow (segreLayerRow e i)).1 := by
  have qp : 0<q := zero_lt_one.trans_le one
  let u := min (2*e.val) i.val
  have bound : A≤C*q^((u:ℝ)/2) := by
    by_cases h : 2*e.val ≤ i.val
    · rw [show u=2*e.val from min_eq_left h]
      simpa using count
    · rw [show u=i.val from min_eq_right (le_of_not_ge h)]
      exact weight
  have le : (u:ℝ)/2≤(max 3 u:ℕ)/2 := by gcongr; exact le_max_right .. 
  have equal : 2+((max 3 u:ℕ):ℝ)/2=(segreNonoppositeRow (segreLayerRow e i)).1 := by
    change _=(7+(↑(max 3 u-3):ℝ))/2
    rw [Nat.cast_sub (le_max_left 3 u)]
    push_cast
    ring
  calc
    q^2*A ≤ q^2*(C*q^((max 3 u:ℕ)/2:ℝ)) := by
      gcongr
      exact bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one le) pos)
    _ = C*q^(segreNonoppositeRow (segreLayerRow e i)).1 := by
      rw [←equal,Real.rpow_add qp,Real.rpow_two];ring

set_option maxHeartbeats 950000 in
/-- The factor q² is included. The indices are the original parameters
(p,v,c,ℓ) of the adapted rational free plane. -/
theorem trilinear_nonoppositeTraceRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (H : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4), (∀ i,M.outputs i=geometric (H.outputs i)) →
      SegreEndpointGeometry M → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      rows (fun y : Vec k (8+8) ↦ (Fintype.card k:ℂ)^2*twoEndpointTrace H M ψ (front y) (back y))
        segreNonoppositeTable b C := by
  classical
  obtain ⟨B,inputs⟩ := endpointTwists_inputs twoEndpointGeometry 4 4
  obtain ⟨b,p,layers⟩ := trilinear_nonoppositeFourierLayers A false fourier B
  obtain ⟨c,cp,all⟩ := topTwist_trivialBound B
  obtain ⟨m,r,cut⟩ := extensionSum_of_geometricRank A trace betti B
  let C := max c (m:ℝ)
  let J := Option (Fin 5 × Fin 13)
  let number : J → Fin 6 := fun s ↦ s.elim 0 (fun z ↦ segreLayerRow z.1 z.2)
  let R := segreNonoppositeRow ∘ number
  let d := 17+b
  refine ⟨C,16+Fintype.card J*(16+d)+Fintype.card J,max (max p r) 2,cp.trans_le (le_max_left ..),?_⟩
  intro k _ _ high H M defn geo ψ nt
  let ι := algebraMap k (Alg k)
  let T := endpointTwists H M
  obtain ⟨size,_⟩ := inputs k H M defn
  have output z x : T.D z x=segreEndpointCoefficients M (front (n:=4) z) x :=
    (twist_output_value ι H M z x).trans (congrArg (fun v ↦ Fin.append (back x 1 • v) (front x))
      (funext fun i ↦ congrArg (eval _) (defn i).symm))
  have localRows := layers k (lt_of_le_of_lt ((le_max_left ..).trans (le_max_left ..)) high)
    M T ψ geo (fun _ ↦ rfl) output nt size (fun _ ↦ rfl)
  let S : J → Set (Vec (Alg k) (8+8)) := fun s ↦ s.elim Set.univ (fun z ↦ segreStalkLayer A T ψ z.1 z.2)
  have complex : ∀ s,complexity (S s) d := by
    intro s
    rcases s with _|⟨e,i⟩
    · let whole : Chart (Alg k) 16 := ⟨[],[]⟩
      exact ⟨by dsimp [d];omega,[whole],by simp [d];omega,by simp [whole,Chart.bounded],by simp [S,whole,Chart.carrier]⟩
    · exact ((localRows e i).1).enlarge (by dsimp [d];omega)
  have dims : ∀ s,codimAtLeast (S s) (R s).2 := by
    intro s
    rcases s with _|⟨e,i⟩
    · exact Or.inr ⟨by decide,by simp [S,R,number,segreNonoppositeRow,affineDim_univ]⟩
    · exact (localRows e i).2
  have cap : ∀ s,(R s).2≤8+8 := fun s ↦ (by decide : ∀ j : Fin 6,(segreNonoppositeRow j).2≤16) (number s)
  have odd : ringChar k≠2 := ne_of_gt ((le_max_right ..).trans_lt high)
  let q := residueSize k
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  let G (y : Vec k (8+8)) := (Fintype.card k:ℂ)^2*twoEndpointTrace H M ψ (front y) (back y)
  have cover (y : Vec k (8+8)) : ∃ s,geomGrid (S s) y ∧ ‖G y‖≤C*q^(R s).1 := by
    let z : Vec k 8 := front y
    let w : Vec k 8 := back y
    let z' := extendVec ι z
    let w' := extendVec ι w
    have joined : extendVec ι y=Fin.append z' w' := Fin.append_castAdd_natAdd.symm
    let X := twoEndpointFiber M (front (n:=4) z') (back (m:=4) z')
    let V := extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)
    have eq : ‖G y‖=q^2*‖V‖ := by rw [show V=twoEndpointTrace H M ψ z w from endpointTwists_trace H M ψ z w];simp [G,z,w,q,residueSize]
    have zero (h : V=0) : ∃ s,geomGrid (S s) y ∧ ‖G y‖≤C*q^(R s).1 := by
      refine ⟨none,Set.mem_univ _,?_⟩
      rw [eq,h,norm_zero,mul_zero]
      exact mul_nonneg (cp.le.trans (le_max_left ..)) (Real.rpow_nonneg (zero_le_one.trans one) _)
    rcases geo.dimension (front (n:=4) z') (back (m:=4) z') with empty|⟨e,dim,le⟩
    · apply zero
      change extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)=0
      rw [polynomialTwists_trace T rfl]
      have hX : T.domain (extendVec (algebraMap k (Alg k)) z)=∅ := empty
      simp only [hX,phaseSum,geomGrid,Set.notMem_empty,Set.mem_ofPred_eq,ite_false,Finset.sum_const_zero]
    let E : Fin 5 := ⟨e,by omega⟩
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
      · change affineDim (T.domain (front (n:=8) (extendVec ι y)))=e ∧
          A.rank T.family ψ (Fin.append (front (n:=8) (extendVec ι y)) (back (m:=8) (extendVec ι y))) i≠0
        exact ⟨grade,Fin.append_castAdd_natAdd.symm ▸ nz⟩
      rw [eq]
      apply segreScaledTrace_bound one (cp.le.trans (le_max_left ..)) E i
      · exact (all k _ _ _ T ψ size rfl z w e grade).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (zero_le_one.trans one) _))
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
  obtain ⟨U,cx,pointwise⟩ := rows_of_finiteSupports R S G C cap complex dims cover
  refine ⟨U,?_,?_⟩
  · intro a ha
    obtain ⟨j,rfl⟩ := (finiteSupportTable_mem segreNonoppositeRow a).mp ha
    let i : Fin 13 := ⟨3+j.val,by have := j.isLt;omega⟩
    have active : segreLayerRow 4 i=j := by apply Fin.ext; dsimp [segreLayerRow,i];have := j.isLt;omega
    exact cx _ ((finiteSupportTable_mem R _).mpr ⟨some (4,i),congrArg segreNonoppositeRow active⟩)
  · intro y
    obtain ⟨a,ha,mem,val⟩ := pointwise y
    obtain ⟨s,rfl⟩ := (finiteSupportTable_mem R a).mp ha
    exact ⟨_,(finiteSupportTable_mem segreNonoppositeRow _).mpr ⟨number s,rfl⟩,mem,val⟩

end DimensionGrowth
