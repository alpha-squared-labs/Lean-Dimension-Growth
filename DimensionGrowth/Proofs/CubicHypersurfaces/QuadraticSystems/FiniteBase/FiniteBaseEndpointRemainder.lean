/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.ZeroEndpointIntersections
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase

/-! The part of the full endpoint sum on which at least one quadratic
output vanishes. Outside v=H(p)=0 it has dimension at most two, even
above a three-dimensional two-nonzero-endpoint fibre. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

@[expose] def endpointZeroParameters (M : NormalForms k t f) : Set (Vec k (t+f)) :=
  {z | M.mapValue (front z)=0 ∧ (back z : Vec k f)=0}

theorem endpointZeroParameters_complexity (t f : ℕ) : ∃ b, ∀ (k : Type) [Field k] (M : NormalForms k t f),
    complexity (endpointZeroParameters M) b := by
  let b := 2*f+2
  refine ⟨t+f+b+1,?_⟩
  intro k _ M
  let A (i : Fin f) := rename (Fin.castAdd f) (M.outputs i)
  let V (i : Fin f) : Poly k (t+f) := X (i.natAdd t)
  let C : Chart k (t+f) := ⟨List.ofFn A++List.ofFn V,[]⟩
  have cap : C.bounded b := by
    refine ⟨by simp [C,b]; omega,?_⟩
    intro g hg
    simp only [C,List.append_nil,List.mem_append,List.mem_ofFn] at hg
    rcases hg with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (totalDegree_rename_le ..).trans ((M.quadratic i).totalDegree_le.trans (by dsimp [b];omega))
    · exact (totalDegree_X ..).le.trans (by dsimp [b];omega)
  convert Chart.complexity_carrier cap using 1
  ext z
  simp only [endpointZeroParameters,C,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_append,List.forall_mem_ofFn_iff,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,A,V,eval_rename,eval_X,_root_.funext_iff,
    NormalForms.mapValue,Pi.zero_apply]
  rfl

theorem endpointZeroParameters_codim [Infinite k] (M : NormalForms k t f) (base : M.base.Finite) :
    codimAtLeast (endpointZeroParameters M) (t+f-1) :=
  zeroFrequencyBase_codim M 1 (normalForms_finiteBase_zeroFiber_dimAtMost M base)

private theorem endpointRemainder_dimension [Infinite k] (M : NormalForms k t f) (base : M.base.Finite)
    (p : Vec k t) (v : Vec k f) (off : ¬(M.mapValue p=0 ∧ v=0)) :
    dimAtMost (fullEndpointFiber M p v \ twoEndpointFiber M p v) 2 := by
  have two : dimAtMost (twoZeroEndpointsFiber M p v) 2 := by
    by_cases out : M.mapValue p=0
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ off ⟨out,h.2.2.2⟩)
    exact twoZeroEndpoints_dimension M p v (d:=0)
      (dimAtMost_zero_of_finite (normalForms_finiteBase_translatedZeros M base p out))
  apply dimAtMost_subset _ (dimAtMost_union (finiteBase_oneZeroEndpoint M base p v) two)
  intro z hz
  have parts := (fullEndpointFiber_partition M p v) ▸ hz.1
  rcases parts with ((hit | one) | both)
  · exact (hz.2 hit).elim
  · exact Or.inl one
  · exact Or.inr both

/-- A three-dimensional full fibre off the simultaneous zero parameters
has a three-dimensional part with two nonzero endpoint outputs. -/
theorem finiteBase_threeEndpoint_nonzero {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}
    (M : NormalForms k 4 f) (base : M.base.Finite) (p : Vec k 4) (v : Vec k f)
    (three : affineDim (fullEndpointFiber M p v)=3) (off : ¬(M.mapValue p=0 ∧ v=0)) :
    affineDim (twoEndpointFiber M p v)=3 := by
  rcases (finiteBase_fullEndpoint_dimension M base p v).2 three with two | zero
  · exact two
  have sub : twoZeroEndpointsFiber M p v⊆fullEndpointFiber M p v \ twoEndpointFiber M p v := by
    intro z hz
    exact ⟨(fullEndpointFiber_partition M p v) ▸ Or.inr hz,fun h ↦ h.2.1 hz.2.1⟩
  have small := affineDim_le_of_dimAtMost (dimAtMost_subset sub (endpointRemainder_dimension M base p v off))
  rw [zero] at small
  norm_num at small

/-- All omitted endpoints, counted with an arbitrary phase on the
original ground-field grid, contribute O(q²) away from the zero
displacement-output locus. The bound precedes the field and system. -/
theorem finiteBase_endpointTraceRemainder (t f : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (M : NormalForms (Alg k) t f),
      M.base.Finite → ∀ (p : Vec (Alg k) t) (v : Vec (Alg k) f), ¬(M.mapValue p=0 ∧ v=0) →
      ∀ (ψ : AddChar k ℂ) (g : Vec k (t+2) → k),
        ‖phaseSum ψ {x | geomGrid (fullEndpointFiber M p v) x} g‖ ≤
        ‖phaseSum ψ {x | geomGrid (twoEndpointFiber M p v) x} g‖ + C*residueSize k^2 := by
  obtain ⟨b,twos⟩ := twoEndpointFamily_complexity t f
  obtain ⟨d,complement⟩ := constructibleComplement_bound (t+2) b
  let a := (t+f)+(t+2)+(f+5)+1
  obtain ⟨c,count⟩ := finiteFieldConstructible_count (a+d+a*d) (t+2)
  refine ⟨max c 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  intro k _ _ M base p v off ψ g
  let F := fullEndpointFiber M p v
  let T := twoEndpointFiber M p v
  let R := F \ T
  have frontEq : front (Fin.append p v)=p := funext (Fin.append_left p v)
  have backEq : back (Fin.append p v)=v := funext (Fin.append_right p v)
  have cf : complexity F a := by
    simpa only [fullEndpointFamily_fibre,frontEq,backEq] using (fullEndpointFamily_complexity M).fibre (Fin.append p v)
  have ct : complexity T b := by
    simpa only [endpointFamily_fibre,frontEq,backEq] using (twos _ M).fibre (Fin.append p v)
  have cx : complexity R (a+d+a*d) := cf.inter (complement _ T ct)
  have cap := (count k R 2 cx (endpointRemainder_dimension M base p v off)).2
  have sub : T⊆F := fun _ h ↦ ⟨h.1,h.2.2.2⟩
  have split : phaseSum ψ {x | geomGrid F x} g =
      phaseSum ψ {x | geomGrid T x} g+phaseSum ψ {x | geomGrid R x} g := by
    unfold phaseSum
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases ht : geomGrid T x
    · have hf : geomGrid F x := sub ht
      have hr : ¬geomGrid R x := fun h ↦ h.2 ht
      simp [ht,hf,hr]
    · have hr : geomGrid R x ↔ geomGrid F x := ⟨And.left,fun hf ↦ ⟨hf,ht⟩⟩
      simp [ht,hr]
  rw [split]
  exact (norm_add_le ..).trans (add_le_add le_rfl (((endpointPhaseSum_le_card ψ _ g).trans cap).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by dsimp [residueSize]; positivity))))

/-- In a ten-variable rational frame the normalized nonopposite sum
is bounded by q⁴ times the moving twist trace plus its omitted endpoints.
The excluded pairs satisfy the nine-condition zero-parameter equations. -/
theorem finiteBase_pair_boundOfTrace :
    ∃ C : ℝ, 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 10)
      (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6),
      M.base.Finite → (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (h l : Vec k 10),
      let z := Fin.append (e h).2 (normalCovector e l)
      let w := Fin.append (e h).1 (tangentCovector e l)
      ¬geomGrid (endpointZeroParameters M) z →
      ‖scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l‖ ≤
        residueSize k^4*(‖twoEndpointTrace H M ψ z w‖+C*residueSize k^2) := by
  obtain ⟨C,cp,error⟩ := finiteBase_endpointTraceRemainder 4 6
  refine ⟨C,cp,?_⟩
  intro k _ _ F e H M base defn form ψ nt h l z w off
  let φ := algebraMap k (Alg k)
  let c := (e h).1
  let p := (e h).2
  let v := normalCovector e l
  let u := tangentCovector e l
  let g (s : Vec k (4+2)) := let x := front s
    back s 0*eval x H.residual+back s 1*(dot c (H.mapValue (x+p))+eval (x+p) H.residual)+dot u x
  have head : front (Fin.append p v)=p := funext (Fin.append_left p v)
  have tail : back (Fin.append p v)=v := funext (Fin.append_right p v)
  have out (x) : extendVec φ (H.mapValue x)=M.mapValue (extendVec φ x) := by
    funext i
    change φ (eval x (H.outputs i))=eval _ (M.outputs i)
    rw [defn]
    exact MvPolynomial.map_eval φ x (H.outputs i)
  have away : ¬(M.mapValue (extendVec φ p)=0 ∧ extendVec φ v=0) := by
    apply mt _ off
    intro inside
    change M.mapValue (extendVec φ (front (Fin.append p v)))=0 ∧ extendVec φ (back (Fin.append p v))=0
    rwa [head,tail]
  have small := error k M base (extendVec φ p) (extendVec φ v) away ψ g
  have traceEq : twoEndpointTrace H M ψ z w =
      phaseSum ψ {x | geomGrid (twoEndpointFiber M (extendVec φ p) (extendVec φ v)) x} g := by
    unfold twoEndpointTrace
    rw [show z=Fin.append p v from rfl,head,tail]
    apply congrArg (phaseSum ψ _)
    funext s
    let t : Vec k 4 := front s
    let b := back s 0
    let r := back s 1
    change b*eval t H.residual+r*eval (t+p) H.residual+
      dot (Fin.append c u) (Fin.append (r • H.mapValue (t+p)) t)=
      b*eval t H.residual+r*(dot c (H.mapValue (t+p))+eval (t+p) H.residual)+dot u t
    have pairing : dot (Fin.append c u) (Fin.append (r • H.mapValue (t+p)) t)=
        r*dot c (H.mapValue (t+p))+dot u t := by
      have block (a : Vec k 6) := (show dot (Fin.append c u) (Fin.append a t)=dot c a+dot u t by
        rw [dot,Fin.sum_univ_add (a:=6) (b:=4)]
        simp [dot,-Fin.natAdd_eq_addNat])
      rw [block]
      exact congrArg (·+dot u t) (dotProduct_smul _ _ _)
    rw [pairing]; ring
  have formula := normalPair_exactOrthogonality F e M H.mapValue (fun x ↦ eval x H.residual) out form ψ nt h l
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  rw [formula,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast,traceEq]
  change q⁻¹^2*q^6*‖phaseSum ψ _ g‖≤q^4*_
  rw [show q⁻¹^2*q^6=q^4 by field_simp]
  exact mul_le_mul_of_nonneg_left small (pow_nonneg qp.le _)

end DimensionGrowth
