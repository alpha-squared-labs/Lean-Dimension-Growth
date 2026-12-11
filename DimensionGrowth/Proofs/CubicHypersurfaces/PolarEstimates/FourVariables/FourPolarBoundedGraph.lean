/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarGraphModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarGeometricEndpoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarGraphOffsets
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarOffsetCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarIntegerGraphs
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarOriginalWeight

/-! Reassemble the original number-field box from a bounded graph. A
hypersurface of exceptional offsets can pay one extra power of the original
relative height. Both bounds use the same weight and displacement. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module Matrix Filter
open scoped Classical SchwartzMap Topology
namespace DimensionGrowth

/-- A slice property may test rational points, geometric points, or both. -/
abbrev FourPolarGraphTest (m : ℕ) :=
  ∀ (k : Type) [Field k], Set (Vec k m) → Set (Vec (Alg k) m) → Prop

/-- Bounds for an arbitrary offset and an offset with the prescribed projective
model, measured on the original integral-basis product weight. -/
def FourPolarOffsetEstimatesFor (K : Type) [Field K] [NumberField K] (m : ℕ) (isolated : Bool)
    (test : FourPolarGraphTest m) (α β : ℝ) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) : Prop :=
  ∀ (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ)) (P : ℝ), 1≤P → (∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) →
  (∀ t>0, ∀ x : Vec (𝓞 K) m,cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (P*t^(finrank ℚ K))) →
  ∀ M ≥ (1:ℝ), ∃ g ≥ (0:ℝ), ∃ e ≥ (0:ℝ), ∃ p : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀,
    ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
    ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
    letI : J.IsMaximal := big.2.1.isMaximal big.1
    letI := Ideal.Quotient.field J
    ∀ [Fintype (𝓞 K ⧸ J)], p<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
    ∀ (q f : Poly (𝓞 K ⧸ J) m) (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 →
      q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
      affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=↑(m-2) →
      fourPolarGraphInfinity isolated (atInfinity q) (atInfinity f) →
      ∀ h : Vec (𝓞 K) m, (∀ i,h i∈I ∧ integralWidth (h i:K) (M*B)) → ∀ l : Vec (𝓞 K ⧸ J) m,
      let red := Ideal.Quotient.mk J
      let S := ∑' x,shiftProduct b w t ht h x*((centered (f+q) Set.univ (red ∘ x)*
        centered f Set.univ (red ∘ x))*ψ (dot l (red ∘ x)))
      ‖S‖≤e*B^β ∧ (test (𝓞 K ⧸ J) {x | eval x q=0 ∧ eval x f=0}
        {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0} → ‖S‖≤g*B^α)

abbrev FourPolarOffsetEstimates (K : Type) [Field K] [NumberField K] (m : ℕ) (isolated : Bool)
    (α β : ℝ) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) : Prop :=
  FourPolarOffsetEstimatesFor K m isolated (fun _ _ S _ ↦ fourPolarGraphProjectiveModel isolated S) α β b

/-- The resulting bound for the original weighted correlation; the graph,
exceptional equation and projective models can depend on the displacement. -/
theorem fourPolar_boundedGraphCorrelationFor (K : Type) [Field K] [NumberField K] (m s D d : ℕ)
    (isolated : Bool) (test : FourPolarGraphTest m) (α β : ℝ) (jump : β≤α+1) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (A : ℝ) (ao : 1≤A) (prices : FourPolarOffsetEstimatesFor K m isolated test α β b) :
    ∃ C ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)], p₀<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
      ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (F : Poly (𝓞 K) (m+(s+1))), F.IsHomogeneous 3 →
      ∀ h : Vec (𝓞 K) (m+(s+1)), (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) →
      ∀ W : Matrix (Fin (s+1)) (Fin m) (Fin (D+1)),
      let red := Ideal.Quotient.mk J
      let L := (polarIntegerGraph (𝓞 K ⧸ J) W).mulVecLin
      let G := linearPullback (polarGraphShear L) (map red F)
      let v := Fin.append (front (red ∘ h)) (back (red ∘ h)-L (front (red ∘ h)))
      let f₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) (s+1)) G
      let q₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) (s+1)) (polar G v)
      f₀≠0 → q₀≠0 → singularCone (geometric f₀)⊆{0} →
      affineDim {x | eval x (geometric q₀)=0 ∧ eval x (geometric f₀)=0}=↑(m-2) →
      fourPolarGraphInfinity isolated (geometric q₀) (geometric f₀) →
      ∀ E : Poly (Alg (𝓞 K ⧸ J)) (s+1), E≠0 → E.totalDegree≤d →
      (∀ z : Vec (𝓞 K ⧸ J) (s+1), eval (algebraMap _ _ ∘ z) E≠0 →
        test (𝓞 K ⧸ J) {x | eval (Fin.append x z) G=0 ∧ eval (Fin.append x z+v) G=0}
          {x | let y := Fin.append x (algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J)) ∘ z)
            eval y (geometric G)=0 ∧ eval (y+algebraMap _ _ ∘ v) (geometric G)=0}) →
      |corr F J B h|≤C*B^(((s+1:ℕ):ℝ)+α) := by
  let R := (2:ℝ)^finrank ℚ K
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  obtain ⟨u,w,P,po,hw,cut,fibres⟩ := fourPolar_graphOffsetCorrelation K m (s+1) b
  let V := max A (max P R)
  have av : A≤V := le_max_left .. 
  have pv : P≤V := (le_max_left ..).trans (le_max_right ..)
  obtain ⟨M,vm,graphWidth⟩ := boundedIntegerGraph_width K m (s+1) D V (ao.trans av)
  have mo := (ao.trans av).trans vm
  have avm := av.trans vm
  let N := R*M
  have no : 1≤N := one_le_mul_of_one_le_of_one_le ro mo
  obtain ⟨c,cp,B₁,offsets⟩ := fibres M ((le_max_right A (max P R)).trans vm)
  obtain ⟨g,gp,e,ep,p,B₂,localCost⟩ := prices u w P po hw (cut m) M mo
  obtain ⟨B₄,threshold⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop
    (R*N)).and (eventually_ge_atTop (1:ℝ)))
  let total := ((3:ℝ)^finrank ℚ K*N)^(s+1)
  let j := ((s+1:ℕ):ℝ)*d*((3:ℝ)^finrank ℚ K*N)^s
  have mpos : 0≤total := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans no)) _
  have jpos : 0≤j := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans no)) _)
  refine ⟨c*(total*g+j*e),mul_nonneg cp.le (add_nonneg (mul_nonneg mpos gp) (mul_nonneg jpos ep)),
    max 3 p,max (max B₁ B₂) B₄,?_⟩
  intro B high I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ large prime ψ nontriv F hom h box W red L G v f₀ q₀ nf nq sf dim clean E ne deg smooth
  let k := 𝓞 K ⧸ J
  have pair := (le_max_left ..).trans high
  obtain ⟨room,bo⟩ := threshold B ((le_max_right ..).trans high)
  have bp := zero_lt_one.trans_le bo
  have char : 3<ringChar k := (le_max_left ..).trans_lt large
  have nonzero (j : ℕ) (pos : 0<j) (small : j≤3) : (j:k)≠0 := fun zero ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k j).mp zero))
  let _ : NeZero (2:k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  have pd := (le_max_right 3 p).trans_lt large
  let t := B^(finrank ℚ K:ℝ)⁻¹
  have tp : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^(finrank ℚ K)=B := by
    dsimp only [t];rw [←Real.rpow_natCast,←Real.rpow_mul bp.le,inv_mul_cancel₀,Real.rpow_one]
    exact_mod_cast (Nat.ne_of_gt (Module.finrank_pos (R:=ℚ) (M:=K)))
  obtain ⟨T,boxT,cardT,whole⟩ := offsets B ((le_max_left ..).trans pair)
  let lift (x : Vec (𝓞 K) m) := polarIntegerGraph (𝓞 K) W *ᵥ x
  have mapped (x) : red ∘ lift x=L (red ∘ x) := by
    funext i
    simp [lift,L,polarIntegerGraph,Matrix.mulVec,dotProduct,red,Function.comp_def]
  have shift (i : Fin m) : h (i.castAdd (s+1))∈I ∧ integralWidth (h (i.castAdd (s+1)):K) (M*B) :=
    ⟨(box _).1,(box _).2.1,fun v ↦ ((box _).2.2 v).trans (mul_le_mul_of_nonneg_right avm bp.le)⟩
  have lifted (x) (nx : shiftProduct b w t tp (front (m:=m) h) x≠0) :
      ∀ i,integralWidth (lift x i:K) (M*B) := by
    apply graphWidth B bp.le W x
    have xcut : cutoffProduct b u t x≠0 := fun zero ↦ nx (by rw [shiftProduct_endpoints b (fun z ↦ (hw z).1),zero];simp)
    exact fun i ↦ ⟨(cut m t tp x xcut i).1,fun a ↦ ((cut m t tp x xcut i).2 a).trans (by rw [vol];gcongr)⟩
  let ρ := (algebraMap k (Alg k)).comp red
  let bad (z : Vec (𝓞 K) (s+1)) := eval (ρ ∘ z) E=0
  let cost (z : Vec (𝓞 K) (s+1)) := if bad z then e*B^β else g*B^α
  have price (z) (_ : z∈T) : 0≤cost z := by dsimp only [cost];split <;> positivity
  have ng := homogeneous_linearPullback (polarGraphShear L) (hom.map red)
  have hv : polarGraphShear L v=red ∘ h := by
    rw [show v=Fin.append _ _ from rfl,polarGraphShear_append,sub_add_cancel]
    exact Fin.append_castAdd_natAdd
  have localBound (z : Vec (𝓞 K) (s+1)) (_ : z∈T) (l : Vec k m) :
      ‖∑' x : Vec (𝓞 K) m,
        let y := Fin.append x (z+lift x)
        shiftProduct b w t tp (front h) x*((integralCentered F J (y+h):ℂ)*(integralCentered F J y:ℂ))*
          ψ (dot l (red ∘ x))‖≤cost z := by
    obtain ⟨a,f,ad,fd,ia,iff',on⟩ := polarSlice_parallelEquations G ng v nf nq (red ∘ z)
    have top : smoothTop f := by change singularCone (atInfinity f)⊆{0};rw [iff'];exact sf
    have ydim : affineDim {x | eval x (atInfinity a)=0 ∧ eval x (atInfinity f)=0}=↑(m-2) := by rw [ia,iff'];exact dim
    have ys : fourPolarGraphInfinity isolated (atInfinity a) (atInfinity f) := by rw [ia,iff'];exact clean
    have repr (x : Vec (𝓞 K) m) : polarGraphShear L (Fin.append (red ∘ x) (red ∘ z))=red ∘ Fin.append x (z+lift x) := by
      rw [polarGraphShear_append,←mapped]
      funext i;cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
    have same (x : Vec (𝓞 K) m) :
        let y := Fin.append x (z+lift x)
        (integralCentered F J (y+h):ℂ)*(integralCentered F J y:ℂ)=
          centered (f+a) Set.univ (red ∘ x)*centered f Set.univ (red ∘ x) := by
      intro y
      obtain ⟨left,right⟩ := on (red ∘ x)
      change _=eval _ (linearPullback _ _) at left right
      rw [eval_linearPullback,repr] at left
      rw [eval_linearPullback,map_add (polarGraphShear L),repr,hv] at right
      have plus : red ∘ (y+h)=(red ∘ y)+(red ∘ h) := funext fun i ↦ red.map_add _ _
      rw [←centeredReal_integralReduction J F y,←centeredReal_integralReduction J F (y+h),centeredReal_coe,centeredReal_coe,plus]
      simp only [centered,Set.mem_univ,ite_true,left,right,y]; rfl
    simp only [same,mul_assoc]
    obtain ⟨allOffsets,goodOffset⟩ := localCost B ((le_max_right ..).trans pair) t tp vol I J small big distinct
      pd prime a f ψ nontriv ad fd top ydim ys (front h) shift l
    by_cases exceptions : bad z
    · simpa only [cost,ite_eq_left exceptions,mul_assoc] using allOffsets
    · rw [show cost z=g*B^α by simp [cost,exceptions]]
      have good := smooth (red ∘ z) exceptions
      have agree {E : Type} [Field E] (r u v g : E) (left : u=r) (right : u+v=g) :
          (r=0 ∧ g=0) ↔ (v=0 ∧ u=0) := by
        rw [←left,←right]
        constructor
        · rintro ⟨rfl,h⟩
          exact ⟨by simpa using h,rfl⟩
        · rintro ⟨rfl,rfl⟩;simp
      have rational : {x | eval (Fin.append x (red ∘ z)) G=0 ∧ eval (Fin.append x (red ∘ z)+v) G=0}=
          {x | eval x a=0 ∧ eval x f=0} := Set.ext (fun x ↦ agree _ _ _ _ (on x).1 ((map_add ..).symm.trans (on x).2))
      have geom (x : Vec (Alg k) m) := fourPolar_geometricEndpoints char G ng v (red ∘ z) a f ad fd nf on x
      have geometricEq : {x | let y := Fin.append x (algebraMap k (Alg k) ∘ (red ∘ z))
          eval y (geometric G)=0 ∧ eval (y+algebraMap k (Alg k) ∘ v) (geometric G)=0}=
          {x | eval x (geometric a)=0 ∧ eval x (geometric f)=0} := by
        ext x
        apply agree _ _ _ _ (geom x).1
        simpa only [geometric,map_add] using (geom x).2
      rw [rational,geometricEq] at good
      simpa only [mul_assoc] using goodOffset good
  have corrBound := whole t tp vol J big ψ nontriv F h lift L mapped lifted cost price localBound
  have apart : R*(N*B)<(J.absNorm:ℝ) := calc
    _ = (R*N)*B := by ring
    _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right room bp
    _ = B^(6/5:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
    _ ≤ _ := big.2.2.1
  have few := fourPolar_badOffsetCount K (s+1) d N B no bo J apart E ne deg T (fun z hz ↦ (boxT z).mp hz)
  have localPrice := fourPolar_offsetBudget s B bo T bad total j g e _ _ jump gp ep cardT (by simpa only [Nat.add_sub_cancel] using few)
  exact (corrBound.trans (mul_le_mul_of_nonneg_left localPrice cp.le)).trans_eq (mul_assoc ..).symm


/-- The projective-model specialization used by the four- and five-variable
sections. -/
theorem fourPolar_boundedGraphCorrelation (K : Type) [Field K] [NumberField K] (m s D d : ℕ)
    (isolated : Bool) (α β : ℝ) (jump : β≤α+1) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (A : ℝ) (ao : 1≤A) (prices : FourPolarOffsetEstimates K m isolated α β b) :
    ∃ C ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)], p₀<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
      ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (F : Poly (𝓞 K) (m+(s+1))), F.IsHomogeneous 3 →
      ∀ h : Vec (𝓞 K) (m+(s+1)), (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) →
      ∀ W : Matrix (Fin (s+1)) (Fin m) (Fin (D+1)),
      let red := Ideal.Quotient.mk J
      let L := (polarIntegerGraph (𝓞 K ⧸ J) W).mulVecLin
      let G := linearPullback (polarGraphShear L) (map red F)
      let v := Fin.append (front (red ∘ h)) (back (red ∘ h)-L (front (red ∘ h)))
      let f₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) (s+1)) G
      let q₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) (s+1)) (polar G v)
      f₀≠0 → q₀≠0 → singularCone (geometric f₀)⊆{0} →
      affineDim {x | eval x (geometric q₀)=0 ∧ eval x (geometric f₀)=0}=↑(m-2) →
      fourPolarGraphInfinity isolated (geometric q₀) (geometric f₀) →
      ∀ E : Poly (Alg (𝓞 K ⧸ J)) (s+1), E≠0 → E.totalDegree≤d →
      (∀ z : Vec (𝓞 K ⧸ J) (s+1), eval (algebraMap _ _ ∘ z) E≠0 →
        fourPolarGraphProjectiveModel isolated {x | eval (Fin.append x z) G=0 ∧ eval (Fin.append x z+v) G=0}) →
      |corr F J B h|≤C*B^(((s+1:ℕ):ℝ)+α) :=
  fourPolar_boundedGraphCorrelationFor K m s D d isolated
    (fun _ _ S _ ↦ fourPolarGraphProjectiveModel isolated S) α β jump b A ao prices

end DimensionGrowth
