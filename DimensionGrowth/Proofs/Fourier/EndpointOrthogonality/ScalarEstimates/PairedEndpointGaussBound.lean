/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointReducedFibre
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugateNormalLine

/-! Norm bounds for the actual paired transform from the dimension of
its geometric reduced domain. The original field supplies the Gauss
sums on the rational block, including for a nonsplit conjugate pair. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t s j : ℕ}

private def pairIncidenceFrame (N : (Vec k s × Vec k j) ≃ₗ[k] Vec k t) :
    Vec k ((s+2)+j) ≃ₗ[k] Vec k (t+2) :=
  (((splitEndpointCoordinates k (s+2) j).trans ((splitEndpointCoordinates k s 2).prodCongr (LinearEquiv.refl k _))).trans
    endpointExchangeFactors).trans ((N.prodCongr (LinearEquiv.refl k _)).trans (splitEndpointCoordinates k t 2).symm)

private theorem pairIncidenceCoordinates (N : (Vec k s × Vec k j) ≃ₗ[k] Vec k t)
    (z : Vec k (s+2)) (y : Vec k j) :
    let J := pairIncidenceFrame N
    front (J (Fin.append z y))=N (front z,y) ∧ back (J (Fin.append z y))=back z := by
  intro J
  have split : splitEndpointCoordinates k (s+2) j (Fin.append z y)=(z,y) :=
    Prod.ext (funext (Fin.append_left z y)) (funext (Fin.append_right z y))
  let z' : Vec k (t+2) := Fin.append (N (front z,y)) (back z)
  have eq : J (Fin.append z y)=z' := by
    simp only [J,pairIncidenceFrame,LinearEquiv.trans_apply,split];rfl
  rw [eq]
  exact ⟨funext fun i ↦ Fin.append_left _ _ i,funext fun i ↦ Fin.append_right _ _ i⟩

private def pairBlockMask (E : Endpoint k n f t)
    (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) (f+j) × Vec (Alg k) s)) (h : Vec k n) :
    Set (Vec k (s+2)) := {z | let ι := algebraMap k (Alg k)
      let x := R.symm (0,extendVec ι (front z))
      scalars true (back z 0) (back z 1) ∧ x∈E.openSet ∧ x+extendVec ι h∈E.openSet}

private theorem pairBlockMask_translate (E : Endpoint k n f t)
    (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) (f+j) × Vec (Alg k) s)) (h : Vec k n)
    (sat : ∀ w x,x+R.symm (w,0)∈E.openSet ↔ x∈E.openSet) (z : Vec k (s+2)) (w : Vec (Alg k) (f+j)) :
    let ι := algebraMap k (Alg k)
    let x := R.symm (w,extendVec ι (front z))
    z∈pairBlockMask E R h ↔ scalars true (back z 0) (back z 1) ∧ x∈E.openSet ∧ x+extendVec ι h∈E.openSet := by
  intro ι x
  let y := R.symm (0,extendVec ι (front z))
  let u := R.symm (w,0)
  have shift : x=y+u := by
    change R.symm (w,extendVec ι (front z))=R.symm (0,extendVec ι (front z))+R.symm (w,0)
    rw [←map_add];simp
  change (_ ∧ y∈_ ∧ y+_∈_) ↔ _
  rw [shift,show y+u+extendVec ι h=y+extendVec ι h+u by abel,sat,sat]

private theorem pairedBlock_geometricCharts (E : Endpoint k n f t)
    (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) (f+j) × Vec (Alg k) s)) (h l : Vec k n)
    (A : Vec k (s+2) → Mat k (f+j)) (D : Vec k (s+2) → Vec k (f+j)) (G : Vec k (s+2) → k) :
    let ι := algebraMap k (Alg k)
    (∀ a,(R (E.frame.symm (a,0))).2=0) → (∀ w x,x+R.symm (w,0)∈E.openSet ↔ x∈E.openSet) →
    (∀ z w,pairedBlockPhase (geometric E.F) (ι (back z 0)) (ι (back z 1)) (extendVec ι h) (extendVec ι l)
      (R.symm (w,extendVec ι (front z)))=quad ((A z).map ι) w+dot (extendVec ι (D z)) w+ι (G z)) →
    ∃ J : Vec (Alg k) ((s+2)+j) ≃ₗ[Alg k] Vec (Alg k) (t+2),
      ∀ z∈pairBlockMask E R h,quadraticFreePhaseChart (A z) (D z)
        {y | J (Fin.append (extendVec ι z) y)∈(E.reduced h l true).domain 0} := by
  intro ι inside sat model
  obtain ⟨e,N,free,normal⟩ := endpointContainingBlock_frame R E.frame inside
  let J := pairIncidenceFrame N
  refine ⟨J,?_⟩
  intro z active
  let K := Alg k
  let b := ι (back z 0)
  let r := ι (back z 1)
  let x := extendVec ι (front z)
  let h' := extendVec ι h
  let l' := extendVec ι l
  let ambient (w : Vec K (f+j)) := R.symm (w,x)
  let base (y : Vec K j) := ambient (e.symm (0,y))
  let tail (y : Vec K j) := N (x,y)
  let coeff (y : Vec K j) := pairedEndpointCoefficient E b r h' l' (tail y)
  let phase (w) := quad ((A z).map ι) w+dot (extendVec ι (D z)) w
  have val (w) : pairedBlockPhase (geometric E.F) b r h' l' (ambient w)=phase w+ι (G z) := model z w
  have split (a y) : ambient (e.symm (a,y))=base y+E.frame.symm (a,0) := by
    rw [←free a]
    change R.symm (e.symm (a,y),x)=R.symm (e.symm (0,y),x)+R.symm (e.symm (a,0),0)
    rw [←map_add]
    apply congrArg R.symm
    apply Prod.ext _ (add_zero _).symm
    change e.symm (a,y)=e.symm (0,y)+e.symm (a,0)
    rw [←map_add];simp
  refine ⟨e,coeff,fun y ↦ phase (e.symm (0,y)),fun a y ↦ ?_,?_⟩
  · have eq := pairedBlockPhase_freeDelta E h' l' (base y) a b r
    rw [←split,val,show pairedBlockPhase (geometric E.F) b r h' l' (base y)=_ from val (e.symm (0,y)),
      show (E.frame (base y)).2=tail y from normal x y] at eq
    change phase (e.symm (a,y))=dot a (coeff y)+phase (e.symm (0,y))
    exact add_right_cancel (eq.trans (add_assoc _ _ _).symm)
  · ext y
    let u := J (Fin.append (extendVec ι z) y)
    have coordinates := pairIncidenceCoordinates N (extendVec ι z) y
    have head : front u=tail y := coordinates.1
    have leftScalar : back u 0=b := congrFun coordinates.2 0
    have rightScalar : back u 1=r := congrFun coordinates.2 1
    have kept := (pairBlockMask_translate E R h sat z (e.symm (0,y))).1 active
    have first : tail y∈E.normalOpen := by
      rw [show tail y=(E.frame (base y)).2 from (normal x y).symm]
      exact (E.open_eq _).1 kept.2.1
    have second : tail y+(E.frame h').2∈E.normalOpen := by
      have mem : (E.frame (base y+h')).2∈E.normalOpen := (E.open_eq _).1 kept.2.2
      rw [map_add] at mem
      change (E.frame (base y)).2+(E.frame h').2∈E.normalOpen at mem
      rwa [show (E.frame (base y)).2=tail y from normal x y] at mem
    have sr : scalars true b r := by simpa only [scalars,ite_true,b,r,←map_add,map_ne_zero] using kept.1
    change u∈(E.reduced h l true).domain 0 ↔ coeff y=0
    rw [pairedEndpoint_reduced_mem,head,leftScalar,rightScalar]
    exact ⟨fun h ↦ h.2.2.2,fun h ↦ ⟨sr,first,second,h⟩⟩

/-- A descended block on which the cubic vanishes lets one control each
actual paired Fourier transform by its geometric reduced dimension. -/
theorem pairedEndpoint_pairOnZeroBlock (n f t j s b d : ℕ) (twoFree : 2≤f) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k n f t) (_ : LinearIndependent (Alg k) E.H)
      (e : Vec k n ≃ₗ[k] (Vec k (f+j) × Vec k s))
      (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) (f+j) × Vec (Alg k) s))
      (ψ : AddChar k ℂ) (h l : Vec k n),
      let ι := algebraMap k (Alg k)
      ψ≠1 → ringChar k≠2 → complexity E.openSet b →
      (∀ x,R (extendVec ι x)=(extendVec ι (e x).1,extendVec ι (e x).2)) →
      (∀ a,(R (E.frame.symm (a,0))).2=0) → (∀ w,eval (R.symm (w,0)) (geometric E.F)=0) →
      (∀ w x,x+R.symm (w,0)∈E.openSet ↔ x∈E.openSet) →
      dimAtMost ((E.reduced h l true).domain 0) d →
      ‖E.original ψ h l true‖≤C*residueSize k^(f-2+d) ∧
        ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0) := by
  obtain ⟨B,complex⟩ := pairedEndpoint_reduced_complexity n f t b
  obtain ⟨C,gauss⟩ := quadraticEndpointFamily_bound (s+2) j (((s+2)+j)+B) d f
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro k _ _ E indep e R ψ h l ι nt odd mask over inside zero sat dim
  obtain ⟨A,D,G,model⟩ := pairedBlockPhase_quadraticModels E e R (Ring.two_ne_zero odd) h l over zero
  obtain ⟨J,charts⟩ := pairedBlock_geometricCharts E R h l A D G inside sat fun z ↦ (model z).2
  let X := (E.reduced h l true).domain 0
  let Z := J.toLinearMap ⁻¹' X
  let O := pairBlockMask E R h
  have cx := complexity_linearPullback J.toLinearMap (complex k E indep mask h l)
  have dx : dimAtMost Z d := dimAtMost_of_affineDim_le _ ((linearImage_dimension_le X Z J.toLinearMap
    J.symm.toLinearMap (fun _ hz ↦ hz) (fun z _ ↦ J.symm_apply_apply z)).trans (affineDim_le_of_dimAtMost dim))
  have original (x : Vec k s) (w : Vec k (f+j)) :
      extendVec ι (e.symm (w,x))=R.symm (extendVec ι w,extendVec ι x) := by
    apply R.injective;rw [over,e.apply_symm_apply,R.apply_symm_apply]
  have active (z) (w : Vec k (f+j)) : z∈O ↔ scalars true (back z 0) (back z 1) ∧
      geomGrid E.openSet (e.symm (w,front z)) ∧ geomGrid E.openSet (e.symm (w,front z)+h) := by
    have add : extendVec ι (e.symm (w,front z)+h)=extendVec ι (e.symm (w,front z))+extendVec ι h := by
      ext;simp [extendVec]
    change z∈O ↔ scalars true (back z 0) (back z 1) ∧ extendVec ι (e.symm (w,front z))∈E.openSet ∧
      extendVec ι (e.symm (w,front z)+h)∈E.openSet
    rw [add,original]
    exact pairBlockMask_translate E R h sat z (extendVec ι w)
  have values (z) (w : Vec k (f+j)) : pairedBlockPhase E.F (back z 0) (back z 1) h l (e.symm (w,front z))=
      quad (A z) w+dot (D z) w+G z := by
    apply ι.injective
    have eq : ι (quad (A z) w)=quad ((A z).map ι) (extendVec ι w) := by
      change ι (dot w ((A z) *ᵥ w))=dot (extendVec ι w) (((A z).map ι) *ᵥ extendVec ι w)
      rw [show ι (dot w ((A z) *ᵥ w))=_ from endpoint_extendDot w ((A z) *ᵥ w)]
      exact congrArg (dot (extendVec ι w)) (funext (ι.map_mulVec (A z) w))
    rw [pairedBlockPhase_extend,original,(model z).2,map_add,map_add,eq,
      show ι (dot (D z) w)=_ from endpoint_extendDot (D z) w]
  have trace := pairedEndpoint_quadraticTrace E e ψ h l O A D G active (fun z _ ↦ values z)
  obtain ⟨bound,vanish⟩ := gauss k ψ nt odd Z O A D G cx dx fun z hz ↦ by
    obtain ⟨j,C',g,phase,cut⟩ := charts z hz
    exact ⟨(model z).1,cut ▸ geometricQuadraticFibre_of_freePhase (A z) (model z).1 (D z) j C' g
      (Ring.two_ne_zero odd) phase⟩
  rw [trace]
  constructor
  · rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    let q := residueSize k
    have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    change q⁻¹^2*_≤max 1 C*q^(f-2+d)
    apply (mul_le_mul_of_nonneg_left bound (sq_nonneg q⁻¹)).trans
    calc
      q⁻¹^2*(C*q^(f+d)) = C*q^(f-2+d) := by
        rw [show f+d=2+(f-2+d) by omega,pow_add q 2]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg pos.le _)
  · intro empty
    have ez : Z=∅ := by change J.toLinearMap ⁻¹' X=∅;rw [show X=∅ from empty,Set.preimage_empty]
    rw [vanish ez,mul_zero]

/-- The six-output specialization for a specified rational block. -/
theorem sixQuaternary_pairOnZeroBlock (j s b d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4) (_ : LinearIndependent (Alg k) E.H)
      (e : Vec k 10 ≃ₗ[k] (Vec k (6+j) × Vec k s))
      (R : Vec (Alg k) 10 ≃ₗ[Alg k] (Vec (Alg k) (6+j) × Vec (Alg k) s))
      (ψ : AddChar k ℂ) (h l : Vec k 10),
      let ι := algebraMap k (Alg k)
      ψ≠1 → ringChar k≠2 → complexity E.openSet b →
      (∀ x,R (extendVec ι x)=(extendVec ι (e x).1,extendVec ι (e x).2)) →
      (∀ a,(R (E.frame.symm (a,0))).2=0) → (∀ w,eval (R.symm (w,0)) (geometric E.F)=0) →
      (∀ w x,x+R.symm (w,0)∈E.openSet ↔ x∈E.openSet) →
      dimAtMost ((E.reduced h l true).domain 0) d →
      ‖E.original ψ h l true‖≤C*residueSize k^(4+d) ∧
        ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0) :=
  pairedEndpoint_pairOnZeroBlock 10 6 4 j s b d (by decide)

/-- The uniform original pair bound uses only the vanishing of the
cubic on the sum of the conjugate free planes. -/
theorem quaternary_pairByDimension_of_hullZero (f b d : ℕ) (twoFree : 2≤f) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4),
      LinearIndependent (Alg k) E.H → (∀ w∈endpointGaloisHull E,eval w (geometric E.F)=0) → ∀ (ψ : AddChar k ℂ) (h l : Vec k (f+4)),
      ψ≠1 → ringChar k≠2 → complexity E.openSet b → dimAtMost ((E.reduced h l true).domain 0) d →
      ‖E.original ψ h l true‖≤C*residueSize k^(f-2+d) ∧
        ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0) := by
  classical
  choose C positive bound using fun i : Fin 5 ↦ pairedEndpoint_pairOnZeroBlock (f+4) f 4 i.val (4-i.val) b d twoFree
  let total := ∑ i,C i
  have major (i : Fin 5) : C i≤total := Finset.single_le_sum (f:=C) (fun j _ ↦ (positive j).le) (Finset.mem_univ i)
  refine ⟨total,(positive 0).trans_le (major 0),?_⟩
  intro k _ _ E indep zero ψ h l nt odd mask dim
  let W := planeFieldPoints k (endpointGaloisHull E)
  have desc : baseSpace W=endpointGaloisHull E := baseSpace_of_galoisStable _ (endpointGaloisHull_stable E)
  have inside : geometricEndpointFreePlane E≤baseSpace W := desc ▸ endpointGaloisHull_contains E
  have low : f≤finrank k W := (endpointFramePlane_finrank E.frame).symm.le.trans
    ((Submodule.finrank_mono inside).trans_eq (baseSpace_finrank W))
  have high : finrank k W≤f+4 := (Submodule.finrank_le W).trans_eq (finrank_fin_fun k)
  let i : Fin 5 := ⟨finrank k W-f,by omega⟩
  have rank : finrank k W=f+i.val := by dsimp only [i];omega
  obtain ⟨e,R,over,which⟩ := endpointRationalBlock_frames W rank (s:=4-i.val) (by dsimp [i];omega)
  have inBlock (w) : R.symm (w,0)∈endpointGaloisHull E := desc ▸ (which _).1 (by rw [R.apply_symm_apply])
  obtain ⟨amp,empty⟩ := bound i k E indep e R ψ h l nt odd mask over
    (fun a ↦ (which _).2 (inside (show E.frame.symm (a,0)∈geometricEndpointFreePlane E from by
       change (E.frame (E.frame.symm (a,0))).2=0;rw [E.frame.apply_symm_apply])))
    (fun w ↦ zero _ (inBlock w))
    (fun w x ↦ endpointGaloisHull_mask E _ (inBlock w) x) dim
  exact ⟨amp.trans (mul_le_mul_of_nonneg_right (major i)
    (pow_nonneg (Nat.cast_nonneg (Fintype.card k)) _)),empty⟩

/-- On any bounded open for six independent quaternary quadrics, a
reduced pair domain of dimension at most d gives the original finite
field estimate C q^(4+d). An empty domain gives zero. This applies to
both splitting types and requires no cohomological rank vanishing. -/
theorem sixQuaternary_pairByDimension (b d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4),
      LinearIndependent (Alg k) E.H → ∀ (ψ : AddChar k ℂ) (h l : Vec k 10),
      ψ≠1 → ringChar k≠2 → complexity E.openSet b → dimAtMost ((E.reduced h l true).domain 0) d →
      ‖E.original ψ h l true‖≤C*residueSize k^(4+d) ∧
        ((E.reduced h l true).domain 0=∅ → E.original ψ h l true=0) := by
  obtain ⟨C,pos,bound⟩ := quaternary_pairByDimension_of_hullZero 6 b d (by decide)
  refine ⟨C,pos,?_⟩
  intro k _ _ E indep ψ h l nt odd mask dim
  have two : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
  obtain ⟨v,line⟩ := sixQuaternary_conjugateNormalLine E indep two
  obtain ⟨σ,span⟩ := endpointConjugates_of_commonNormalLine E v (fun τ x hx ↦ line τ ⟨x,hx,rfl⟩)
  exact bound k E indep (endpointGaloisHull_zero_of_twoConjugates E two σ span) ψ h l nt odd mask dim

end DimensionGrowth
