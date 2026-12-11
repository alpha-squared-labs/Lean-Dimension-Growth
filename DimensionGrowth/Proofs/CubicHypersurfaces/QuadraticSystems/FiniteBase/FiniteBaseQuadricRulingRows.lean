/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricRulingFourier
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseIndependentAmplitude
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOrdinaryBase
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! The nonopposite table for the four-output quadratic surface image.
All original points at either vanishing endpoint are retained. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.FiniteBaseQuadricRuling
open EllipticArtinSchreier

private def dependentBase {k : Type} [Field k] (M : NormalForms k 4 4) : Set (Vec k (4+4)) :=
  {z | M.mapValue (front (n:=4) z)=0 ∨ back (m:=4) z∈k ∙ M.mapValue (front (n:=4) z)}

private theorem dependentBase_size : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 4),
    M.base.Finite → complexity (dependentBase M) b ∧ codimAtLeast (dependentBase M) 3 := by
  obtain ⟨c,size⟩ := SingleLineOrdinaryRuling.rulingPairs_size
  refine ⟨(8+(4+4+1))+c,?_⟩
  intro k _ _ M finite
  let P := LinearMap.funLeft k k (Fin.castAdd 4 : Fin 4 → Fin (4+4))
  let Z : DimensionGrowth.Chart k 4 := ⟨List.ofFn M.outputs,[]⟩
  have carrier : Z.carrier=M.fiber 0 := by
    ext x
    simp [Z,DimensionGrowth.Chart.carrier,NormalForms.fiber,NormalForms.mapValue,funext_iff,Fin.forall_fin_succ]
  have bound : Z.bounded 4 := by
    refine ⟨by simp [Z],?_⟩
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show g∈List.ofFn M.outputs by simpa [Z] using hg)
    exact (M.quadratic i).totalDegree_le.trans (by decide)
  let prop := SingleLineOrdinaryRuling.rulingPairs M 0
  have iffP (z) : z∈prop ↔ back (m:=4) z∈k ∙ M.mapValue (front (n:=4) z) := by
    simp only [prop,SingleLineOrdinaryRuling.rulingPairs,Set.mem_ofPred_eq,smul_zero,add_zero,exists_const,Submodule.mem_span_singleton]
    exact exists_congr fun _ ↦ eq_comm
  have eq : dependentBase M=(P ⁻¹' M.fiber 0)∪prop := by
    ext z
    change (_ ∨ _) ↔ (_ ∨ _)
    rw [iffP]
    rfl
  have pSur : Function.Surjective P := LinearMap.funLeft_surjective_of_injective k k _ (Fin.castAdd_injective 4 4)
  have pc := codimAtLeast_surjectivePreimage P pSur (S:=M.fiber 0) (j:=3)
    (Or.inr ⟨by decide,affineDim_le_of_dimAtMost (normalForms_finiteBase_zeroFiber_dimAtMost M finite)⟩)
  have propCod := trilinear_proportional_codim M
  rw [eq]
  refine ⟨complexity_union_add (complexity_linearPullback P (carrier ▸ DimensionGrowth.Chart.complexity_carrier bound))
      (size k M 0).1,codimAtLeast_union pc (codim_subset ?_ propCod le_rfl)⟩
  intro z hz
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((iffP z).mp hz)
  exact ⟨a,ha.symm⟩

/-- The same five rows as in the generic chart hold for four quadratic
cone outputs. Their constants are uniform in the algebraic-closure frame,
the residue field, the residual cubic, and both original parameters. -/
theorem nonoppositeRows (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) :
    ∃ (C : ℝ) (b p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k 8 4 4) (ind : LinearIndependent (Alg k) E.H),
        E.normalOpen=Set.univ → (endpointNormalForms E ind).base.Finite → (endpointNormalForms E ind).hasBinarySquareOutputs →
        ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun s : Vec k (8+8) ↦ E.original ψ (front s) (back s) true)
          (quaternaryFiniteBaseTable 4) b C := by
  let H := base.withGeometricRanks ι
  obtain ⟨p₁,C₁,c₁,amplitude⟩ := quaternaryFinite_geometricPairAmplitude base ι orth 8 4
  obtain ⟨p₂,C₂,_,strong⟩ := quaternaryFinite_independentPairAmplitude base ι orth 8 4
  obtain ⟨a,p₃,layers⟩ := threefold_fourierSupports H fourier (geometricRanks_fibre base ι)
  obtain ⟨b₁,exc⟩ := dependentBase_size
  obtain ⟨b₂,zeros⟩ := endpointZeroParameters_complexity 4 4
  let b := 50+b₁+b₂+a+a
  let C := max C₁ C₂
  refine ⟨C,16+Fintype.card (Fin 5)*(16+b)+Fintype.card (Fin 5),max (max p₁ p₂) p₃,c₁.trans_le (le_max_left ..),?_⟩
  intro k _ _ high E ind mask finite square ψ nt
  let K := Alg k
  let φ := algebraMap k K
  let M := endpointNormalForms E ind
  let L := normalPair_twistFrame E.frame
  obtain ⟨P,onto,read⟩ := normalPair_parameterProjection E.frame
  have prof := layers k (by omega) M finite square ψ nt
  obtain ⟨c₅,d₅⟩ := prof 5 (Or.inl rfl)
  obtain ⟨c₆,d₆⟩ := prof 6 (Or.inr rfl)
  obtain ⟨cx,cd⟩ := exc K M finite
  let X := P ⁻¹' dependentBase M
  let V (i : ℕ) := L.toLinearMap ⁻¹' joint (threefoldSupport H M ψ i)
  let Z := P ⁻¹' endpointZeroParameters M
  let sets : Fin 5 → Set (Vec K 16) := ![Set.univ,Set.univ,X∪V 5,V 6,Z]
  have whole : complexity (Set.univ : Set (Vec K 16)) b := by
    let T : DimensionGrowth.Chart K 16 := ⟨[],[]⟩
    exact ⟨by dsimp [b];omega,[T],by simp [b];omega,by simp [T,DimensionGrowth.Chart.bounded],
      by simp [T,DimensionGrowth.Chart.carrier]⟩
  have all : codimAtLeast (Set.univ : Set (Vec K 16)) 0 := Or.inr ⟨by decide,by simp [affineDim_univ]⟩
  apply rows_of_finiteSupports (b:=b) (quaternaryFiniteBaseRow 4) sets _ C (by intro j;fin_cases j <;> decide)
  · intro j
    fin_cases j
    · exact whole
    · exact whole
    · exact (complexity_union_add (complexity_linearPullback P cx) (complexity_linearPullback L.toLinearMap c₅)).enlarge (by dsimp [b];omega)
    · exact (complexity_linearPullback L.toLinearMap c₆).enlarge (by dsimp [b];omega)
    · exact (complexity_linearPullback P (zeros K M)).enlarge (by dsimp [b];omega)
  · intro j
    fin_cases j
    · exact all
    · exact all
    · exact codimAtLeast_union (codimAtLeast_surjectivePreimage P onto cd)
        (codim_subset Set.Subset.rfl (codimAtLeast_surjectivePreimage L.toLinearMap L.surjective d₅) (by decide : 3≤2*(5-3)))
    · exact codimAtLeast_surjectivePreimage L.toLinearMap L.surjective d₆
    · exact codimAtLeast_surjectivePreimage P onto (endpointZeroParameters_codim M finite)
  intro y
  let h := front (n:=8) y
  let l := back (m:=8) y
  let u := E.frame (extendVec φ h)
  let v := normalCovector E.frame (extendVec φ l)
  let z := Fin.append u.2 v
  let w := Fin.append u.1 (tangentCovector E.frame (extendVec φ l))
  have hp : front (n:=4) z=u.2 := funext (Fin.append_left u.2 v)
  have hv : back (m:=4) z=v := funext (Fin.append_right u.2 v)
  have pz : P (extendVec φ y)=z := read _
  have lw : L (extendVec φ y)=Fin.append z w := normalPair_twistFrame_apply E.frame _
  have sV (i) : extendVec φ y∈V i ↔ w∈threefoldSupport H M ψ i z := by
    change L (extendVec φ y)∈joint (threefoldSupport H M ψ i) ↔ w∈threefoldSupport H M ψ i z
    rw [lw]
    simp [joint,-Fin.natAdd_eq_addNat]
  obtain ⟨num,half⟩ := amplitude k (by omega) E ind mask ψ nt h l
  have pay (x : ℝ) {r : ℝ} (pr : r≤C) (val : ‖E.original ψ h l true‖≤r*residueSize k^x) :
      ‖E.original ψ h l true‖≤C*residueSize k^x :=
    val.trans (mul_le_mul_of_nonneg_right pr (Real.rpow_nonneg (by unfold residueSize;positivity) _))
  change ∃ j,extendVec φ y∈sets j ∧ ‖E.original ψ h l true‖≤C*residueSize k^((quaternaryFiniteBaseRow 4) j).1
  let D := fullEndpointFiber M u.2 v
  by_cases low : dimAtMost D 2
  · refine ⟨1,Set.mem_univ _,pay _ (le_max_left ..) ?_⟩
    convert num 2 low using 3; norm_num [quaternaryFiniteBaseRow]
  have cap := (finiteBase_fullEndpoint_dimension M finite u.2 v).1
  have dim := (attainedDimension (j:=2) cap low).2
  have trivial : ‖E.original ψ h l true‖≤C*residueSize k^(5:ℝ) := pay _ (le_max_left ..)
    (by convert num 3 cap using 3; norm_num)
  by_cases zero : z∈endpointZeroParameters M
  · exact ⟨4,(show P (extendVec φ y)∈endpointZeroParameters M from pz ▸ zero),trivial⟩
  have away : ¬(M.mapValue u.2=0 ∧ v=0) := by
    change ¬(M.mapValue (front z)=0 ∧ back z=0) at zero
    rwa [hp,hv] at zero
  have grade : affineDim (twoEndpointFiber M (front z) (back z))=3 := by
    rw [hp,hv];exact finiteBase_threeEndpoint_nonzero M finite u.2 v dim away
  by_cases six : extendVec φ y∈V 6
  · exact ⟨3,six,trivial⟩
  have off (i) (no : extendVec φ y∉V i) : H.rank
      (geometricPolynomialPhase (twoEndpointFiber M u.2 v) (E.scalarSlicePolynomial h l 0)) ψ 0 i=0 := by
    rw [quaternaryFinite_openPhase_eq E ind h l]
    exact not_ne_iff.mp (fun nz ↦ no ((sV i).mpr ⟨grade,nz⟩))
  have saved : ‖E.original ψ h l true‖≤C*residueSize k^(4+1/2:ℝ) := pay _ (le_max_left ..) (half finite away (off 6 six))
  by_cases middle : extendVec φ y∈X∪V 5
  · exact ⟨2,middle,saved⟩
  have free : ¬(M.mapValue u.2=0 ∨ v∈K ∙ M.mapValue u.2) := by
    intro mem
    apply middle
    left
    change P (extendVec φ y)∈dependentBase M
    rw [pz];change _ ∨ _;rwa [hp,hv]
  have five : extendVec φ y∉V 5 := fun h ↦ middle (Or.inr h)
  refine ⟨1,Set.mem_univ _,pay _ (le_max_right ..) ?_⟩
  exact strong k (by omega) E ind mask ψ nt h l finite (fun nz ↦ free (Or.inl nz)) (fun zz ↦ free (Or.inr zz))
    (fun i hi ↦ hi.elim (fun e ↦ e ▸ off 5 five) (fun e ↦ e ▸ off 6 six))

end DimensionGrowth.FiniteBaseQuadricRuling
