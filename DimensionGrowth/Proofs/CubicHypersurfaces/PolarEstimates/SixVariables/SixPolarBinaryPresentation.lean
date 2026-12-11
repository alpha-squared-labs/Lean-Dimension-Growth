/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryActivity
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputFlagPolars
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The descended binary block of a moving six-output model, in the
coordinates of the original cubic and of its five common polar derivatives. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The two first polars are the two mixed coefficients of a binary
cubic, including in residue characteristic three. -/
private theorem cubicMixedAddition {F : Poly k n} (hom : F.IsHomogeneous 3) (x y : Vec k n) :
    eval (x+y) F=eval x F+eval y F+eval x (polar F y)+eval y (polar F x) := by
  let L : Vec k 2 →ₗ[k] Vec k n :=
    (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0).smulRight x+
      (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).smulRight y
  let P := linearPullback L F
  let u : Vec k 2 := ![1,0]
  let v : Vec k 2 := ![0,1]
  have lu : L u=x := by change (1:k) • x+(0:k) • y=x;simp
  have lv : L v=y := by change (0:k) • x+(1:k) • y=y;simp
  obtain ⟨p,deg,top,_⟩ := binaryForm_univariate P (homogeneous_linearPullback _ hom)
  have basis := congrArg (fun t : Polynomial k ↦ t.homogenize 3)
    (p.as_sum_range_C_mul_X_pow' (show p.natDegree<4 by omega))
  rw [top] at basis
  norm_num [Finset.sum_range_succ] at basis
  have sum : eval (u+v) P=eval u P+eval v P+eval u (polar P v)+eval v (polar P u) := by
    rw [basis]
    simp [u,v,polar,Fin.sum_univ_two,pderiv_X]
    ring
  change eval (u+v) (linearPullback L F)=_ at sum
  simpa only [P,polar_linearPullback,eval_linearPullback,map_add,lu,lv] using sum

private theorem binaryUnit_nonzeroValue (A : Mat k 2) (sym : A.IsSymm) (unit : IsUnit A) (two : (2:k)≠0) :
    ∃ w,quad A w≠0 := by
  by_contra! van
  have zero : A=0 := by
    ext i j
    let u : Vec k 2 := Pi.single i 1
    let v : Vec k 2 := Pi.single j 1
    have plus := van (u+v)
    change (u+v) ⬝ᵥ A *ᵥ (u+v)=0 at plus
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x:=v) (y:=u),
      show u ⬝ᵥ A *ᵥ u=0 from van u,show v ⬝ᵥ A *ᵥ v=0 from van v] at plus
    have cross : u ⬝ᵥ A *ᵥ v=0 := by apply mul_left_cancel₀ two;linear_combination plus
    simpa [u,v,Matrix.mulVec,single_dotProduct,dotProduct_single] using cross
  exact not_isUnit_zero (zero ▸ unit)

private theorem flagTangentPolar {F : Poly k n} (D : Submodule k (Vec k n))
    (zero : ∀ x∈baseSpace D,eval x (geometric F)=0) {y z : Vec k n} (hy : y∈D) (hz : z∈D) :
    eval y (polar F z)=0 := by
  let φ := algebraMap k (Alg k)
  let Y := extendVec φ y
  let Z := extendVec φ z
  have gy : Y∈baseSpace D := Submodule.subset_span ⟨y,hy,rfl⟩
  have gz : Z∈baseSpace D := Submodule.subset_span ⟨z,hz,rfl⟩
  obtain ⟨p,val,der⟩ := affineLine_polar_evaluation (geometric F) Y Z
  have pz : p=0 := Polynomial.funext fun t ↦ (val t).trans
    ((zero _ ((baseSpace D).add_mem gy ((baseSpace D).smul_mem t gz))).trans (by simp))
  have polarZero := der 0
  simp only [pz,Polynomial.derivative_zero,Polynomial.eval_zero,zero_smul,add_zero] at polarZero
  apply φ.injective
  rw [map_zero]
  exact (MvPolynomial.map_eval φ y (polar F z)).trans (by rw [show MvPolynomial.map φ (polar F z)=_ from extendPolar F z];exact polarZero.symm)

private theorem binaryFlag_frame (u : Fin 5 → Vec k 10) (I D W : Submodule k (Vec k 10))
    (π : Vec k 10 →ₗ[k] Vec k 3) (X : Vec k 3 →ₗ[k] Vec k 10) (b : Basis (Fin 2) k W)
    (sum : I⊔W=D) (span : Submodule.span k (Set.range u)=I) (ker : π.ker=D) (sect : ∀ x, π (X x)=x) :
    let U := Fintype.linearCombination k u
    ∃ e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3)),
      (∀ a w x,e.symm (a,Fin.append w x)=U a+(frameEmbedding b w+X x)) ∧
      ∀ y,back (m:=2) (e y).2=π y := by
  intro U
  let B := frameEmbedding b
  let L := U.coprod ((B.coprod X).comp (splitEndpointCoordinates k 2 3).toLinearMap)
  have value (a w x) : L (a,Fin.append w x)=U a+(B w+X x) := by
    change U a+(B (front (Fin.append w x))+X (back (Fin.append w x)))=_
    rw [show front (Fin.append w x)=w from funext (Fin.append_left w x),
      show back (Fin.append w x)=x from funext (Fin.append_right w x)]
  have imU : U.range=I := (Fintype.range_linearCombination k u).trans span
  have imB : B.range=W := by simp [B,frameEmbedding,LinearMap.range_comp]
  have full : Function.Surjective L := by
    intro y
    let x := π y
    have mem : y-X x∈I⊔W := by rw [sum,←ker,LinearMap.mem_ker,map_sub,sect];exact sub_self x
    obtain ⟨p,hp,q,hq,eq⟩ := Submodule.mem_sup.mp mem
    obtain ⟨a,rfl⟩ := imU.ge hp
    obtain ⟨w,rfl⟩ := imB.ge hq
    refine ⟨(a,Fin.append w x),?_⟩
    rw [value,←add_assoc,eq];abel
  have dimensions : finrank k (Vec k 5 × Vec k (2+3))=finrank k (Vec k 10) := by
    simp only [finrank_prod,finrank_fin_fun]
  let e := (LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimensions).mpr full,full⟩).symm
  refine ⟨e,value,fun y ↦ ?_⟩
  obtain ⟨⟨a,z⟩,rfl⟩ := e.symm.surjective y
  rw [e.apply_symm_apply]
  have build := value a (front (m:=2) z) (back (m:=2) z)
  rw [show Fin.append (front (m:=2) z) (back (m:=2) z)=z from Fin.append_castAdd_natAdd ..] at build
  change _=π (L (a,z))
  have zu : π (U a)=0 := LinearMap.mem_ker.mp (ker ▸ sum ▸
    (show I≤I⊔W from le_sup_left) (imU ▸ LinearMap.mem_range_self U a))
  have zw : π (B (front z))=0 := LinearMap.mem_ker.mp (ker ▸ sum ▸
    (show W≤I⊔W from le_sup_right) (imB ▸ LinearMap.mem_range_self B _))
  rw [build,map_add,map_add,zu,zw,sect,zero_add,zero_add]

/-- The mask, ground-field frame and active binary factor are chosen on
the same endpoint and before any choice of additive character. -/
def hasActivePolarBinaryModel (E : Endpoint k 10 6 4) : Prop :=
    ∃ (P : Endpoint k 10 6 4) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (M : SixPolarBinaryModel k),
      P.F=E.F ∧ P.frame=E.frame ∧ P.H=E.H ∧ P.G=E.G ∧
      P.openSet={y | ∃ i : Fin 5,eval y (geometric (polar E.F (e.symm (Pi.single i 1,0))))≠0} ∧
      complexity P.openSet 10 ∧
      (∀ z∈P.normalOpen,(fun j ↦ eval z (E.H j))≠0) ∧ M.factor≠0 ∧
      (∀ a w x,eval (e.symm (a,Fin.append w x)) P.F=dot a (M.ternary.mapValue x)+M.tailValue w x) ∧
      ∀ y,geomGrid P.openSet y ↔ M.ternary.mapValue (back (m:=2) (e y).2)≠0

private theorem activePolarBinaryModel_of_polars [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (I D W : Submodule k (Vec k 10)) (u : Fin 5 → Vec k 10)
    (π : Vec k 10 →ₗ[k] Vec k 3) (H : NormalForms k 3 5) (b : Basis (Fin 2) k W)
    (A : Mat k 2) (c : Vec k 10) (sum : I⊔W=D) (onto : Function.Surjective π)
    (ker : π.ker=D) (span : Submodule.span k (Set.range u)=I)
    (pol : ∀ i,polar E.F (u i)=linearPullback π (H.outputs i))
    (van : ∀ y∈baseSpace D,eval y (geometric E.F)=0) (core : baseSpace I≤geometricEndpointFreePlane E)
    (sym : A.IsSymm) (unit : IsUnit A) (nz : c≠0)
    (pencil : ∀ (i : Fin 10) (w : Vec k 2),eval (frameEmbedding b w) (pderiv i E.F)=c i*quad A w) :
    hasActivePolarBinaryModel E := by
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨X,sectionEq⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have sect (x) : π (X x)=x := DFunLike.congr_fun sectionEq x
  let U := Fintype.linearCombination k u
  let B := frameEmbedding b
  let f := dotProductEquiv k (Fin 10) c
  have Ui (a) : U a∈I := ((Fintype.range_linearCombination k u).trans span) ▸ LinearMap.mem_range_self U a
  have uw (j) : u j∈I := span ▸ Submodule.subset_span ⟨j,rfl⟩
  have inD (w) : B w∈D := sum ▸ (show W≤I⊔W from le_sup_right) (b.equivFun.symm w).property
  have free v (hv : v∈I) : extendVec φ v∈geometricEndpointFreePlane E := core (Submodule.subset_span ⟨v,hv,rfl⟩)
  have groundZero (v) (hv : v∈D) : eval v E.F=0 := by
    apply φ.injective;rw [map_zero]
    exact (MvPolynomial.map_eval φ v E.F).trans (van _ (Submodule.subset_span ⟨v,hv,rfl⟩))
  have coreSing v (hv : v∈I) : v∈singularCone E.F := by
    have s := (endpointNormalForms E indep).singular_of_normalZero E.frame.toLinearMap E.eqn (extendVec φ v) (free _ hv)
    refine ⟨groundZero _ (sum ▸ (show I≤I⊔W from le_sup_left) hv),fun i ↦ ?_⟩
    apply φ.injective;rw [map_zero]
    have der : pderiv i (geometric E.F)=geometric (pderiv i E.F) := pderiv_map ..
    apply (MvPolynomial.map_eval φ v (pderiv i E.F)).trans
    change eval (extendVec φ v) (geometric (pderiv i E.F))=0
    rw [←der];exact s.2 i
  have two : (2:k)≠0 := fun z ↦ (NeZero.ne (2:K)) (by simpa only [map_ofNat,map_zero] using congrArg φ z)
  have gradient (w) : gradientAt E.F (B w)=quad A w • c := funext fun i ↦ (pencil i w).trans (mul_comm ..)
  obtain ⟨axis,anis⟩ := binaryUnit_nonzeroValue A sym unit two
  have annihilator (z) (hz : z∈D) : f z=0 := by
    have t := flagTangentPolar D van (inD axis) hz
    rw [eval_polar_eq_dot_gradient,gradient] at t
    change z ⬝ᵥ (quad A axis • c)=0 at t
    rw [dotProduct_smul,smul_eq_mul,dotProduct_comm z c] at t
    exact (mul_eq_zero.mp t).resolve_left anis
  have active : f.comp X≠0 := by
    intro zero
    apply nz
    apply (dotProductEquiv k (Fin 10)).injective
    rw [map_zero]
    apply LinearMap.ext
    intro y
    have mem : y-X (π y)∈D := by rw [←ker,LinearMap.mem_ker,map_sub,sect,sub_self]
    have z := annihilator _ mem
    rw [map_sub,show f (X (π y))=0 from DFunLike.congr_fun zero (π y),sub_zero] at z
    exact z
  have hom : E.F.IsHomogeneous 3 := IsHomogeneous.of_map φ.injective (endpoint_geometricHomogeneous E)
  let H' := {H with residual := linearPullback X E.F, cubic := homogeneous_linearPullback _ hom}
  let Q (i : Fin 2) := linearPullback X (polar E.F (B (Pi.single i 1)))
  let M : SixPolarBinaryModel k := ⟨H',f.comp X,A,sym,unit,Q,
    fun i ↦ homogeneous_linearPullback _ (cubicPolar_homogeneous hom _)⟩
  obtain ⟨e,build,projection⟩ := binaryFlag_frame u I D W π X b sum span ker sect
  obtain ⟨P,eqF,frame,out,res,openSet,maskBound,avoid⟩ := sixQuaternary_polarEndpointMask E u (fun i ↦ free _ (uw i))
  have coreContribution (y) (a) : eval (U a+y) E.F=dot a (H.mapValue (π y))+eval y E.F := by
    obtain ⟨fu,gu⟩ := coreSing _ (Ui a)
    have nil : eval (U a) (polar E.F y)=0 := by
      rw [eval_polar_eq_dot_gradient,show gradientAt E.F (U a)=0 from funext gu];exact dotProduct_zero _
    have out (i) : eval y (polar E.F (u i))=H.mapValue (π y) i := by rw [pol,eval_linearPullback];rfl
    have lin : eval y (polar E.F (U a))=dot a (H.mapValue (π y)) := by
      let g := dotProductEquiv k (Fin 10) (gradientAt E.F y)
      have s : g (U a)=∑ i,a i*g (u i) := by
        change g (∑ i,a i • u i)=_;rw [map_sum];simp only [map_smul,smul_eq_mul]
      have coord (i) : g (u i)=H.mapValue (π y) i :=
        (dotProduct_comm _ _).trans ((eval_polar_eq_dot_gradient ..).symm.trans (out i))
      rw [eval_polar_eq_dot_gradient]
      exact (dotProduct_comm _ _).trans (s.trans (by simp only [coord];rfl))
    rw [cubicMixedAddition hom,fu,nil,lin];ring
  have mixed (w x) : eval (X x) (polar E.F (B w))=dot (M.linearTerm x) w := by
    let g := (dotProductEquiv k (Fin 10) (gradientAt E.F (X x))).comp B
    have s := dualCoordinates g w
    have coord (j) : g (Pi.single j 1)=M.linearTerm x j := by
      change gradientAt E.F (X x) ⬝ᵥ B (Pi.single j 1)=eval x (linearPullback X (polar E.F (B (Pi.single j 1))))
      rw [eval_linearPullback,eval_polar_eq_dot_gradient];exact dotProduct_comm .. 
    rw [eval_polar_eq_dot_gradient]
    exact (dotProduct_comm _ _).trans (s.trans (by simp only [coord];exact dotProduct_comm ..))
  have binary (w x) : eval (B w) (polar E.F (X x))=M.factor x*quad A w := by
    rw [eval_polar_eq_dot_gradient,gradient]
    change X x ⬝ᵥ (quad A w • c)=c ⬝ᵥ X x*quad A w
    rw [dotProduct_smul,smul_eq_mul,dotProduct_comm (X x) c,mul_comm]
  have axes (i : Fin 5) : e.symm (Pi.single i 1,0)=u i := by
    have id := build (Pi.single i 1) (0:Vec k 2) (0:Vec k 3)
    have nil : Fin.append (0:Vec k 2) (0:Vec k 3)=(0:Vec k 5) := (splitEndpointCoordinates k 2 3).symm.map_zero
    simpa only [nil,map_zero,add_zero,Fintype.linearCombination_apply_single,one_smul] using id
  refine ⟨P,e,M,eqF,frame,out,res,by simpa only [axes] using openSet,maskBound,avoid,active,fun a w x ↦ ?_,fun y ↦ ?_⟩
  · have proj : π (B w+X x)=x := by rw [map_add,show π (B w)=0 from LinearMap.mem_ker.mp (ker ▸ inD w),sect,zero_add]
    rw [eqF,build,coreContribution,proj,cubicMixedAddition hom,groundZero _ (inD w),mixed,binary]
    change _=dot a (H.mapValue x)+(M.factor x*quad A w+dot (M.linearTerm x) w+eval x (linearPullback X E.F))
    rw [eval_linearPullback];ring
  · change extendVec φ y∈P.openSet ↔ M.ternary.mapValue (back (m:=2) (e y).2)≠0
    rw [openSet,projection]
    have val (i) : eval (extendVec φ y) (geometric (polar E.F (u i)))=φ (M.ternary.mapValue (π y) i) := by
      rw [show eval (extendVec φ y) (geometric (polar E.F (u i)))=φ (eval y (polar E.F (u i))) from (MvPolynomial.map_eval ..).symm,
        pol,eval_linearPullback];rfl
    change (∃ i,eval (extendVec φ y) (geometric (polar E.F (u i)))≠0) ↔ _
    simp only [val,map_ne_zero]
    exact ⟨fun ⟨i,h⟩ z ↦ h (congrFun z i),fun nz ↦ by by_contra! h;exact nz (funext h)⟩

/-- A common singular direction has constant polar on each coset of the
sum of the two singular planes. No orbit condition enters this identity. -/
theorem cubicPolar_twoPlaneCore [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (U V : Submodule k (Vec k n)) (uSing : ∀ x∈U,gradientAt F x=0) (vSing : ∀ x∈V,gradientAt F x=0)
    {a d : Vec k n} (ha : a∈U⊓V) (hd : d∈U⊔V) (x : Vec k n) :
    eval (x+d) (polar F a)=eval x (polar F a) := by
  have annih (S : Submodule k (Vec k n)) (quiet : ∀ y∈S,gradientAt F y=0) (mem : a∈S) (z) (hz : z∈S) :
      hessian F a *ᵥ z=0 := by
    have sum := cubicGradient_add hom a z
    rwa [quiet _ (S.add_mem mem hz),quiet _ mem,quiet _ hz,zero_add,add_zero,eq_comm] at sum
  have rad : hessian F a *ᵥ d=0 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hd
    rw [mulVec_add,annih U uSing ha.1 u hu,annih V vSing ha.2 v hv,add_zero]
  have val z : quad (hessian F a) z=2*eval z (polar F a) := by
    rw [←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom a)).2.2 z
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  rw [←val,←val]
  change (x+d) ⬝ᵥ (hessian F a *ᵥ (x+d))=x ⬝ᵥ (hessian F a *ᵥ x)
  rw [mulVec_add,rad,add_zero,add_dotProduct,(hessian_isSymm ..).dotProduct_mulVec_comm (x:=d),rad,dotProduct_zero,add_zero]

/-- The same ground presentation works when the two geometric planes
specialize to individually rational planes. Only their intersection and
sum must have the indicated rational models; the second plane need only
be singular for the same original cubic. -/
theorem sixQuaternary_binaryModelOfPlanePair [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (V : Submodule (Alg k) (Vec (Alg k) 10)) (singV : (V:Set _)⊆singularCone (geometric E.F))
    (I D : Submodule k (Vec k 10)) (core : baseSpace I=geometricEndpointFreePlane E⊓V)
    (hull : baseSpace D=geometricEndpointFreePlane E⊔V) (ri : finrank k I=5) (rd : finrank k D=7) :
    hasActivePolarBinaryModel E := by
  let K := Alg k
  let U := geometricEndpointFreePlane E
  have hom := endpoint_geometricHomogeneous E
  have singU : (U:Set _)⊆singularCone (geometric E.F) := fun x hx ↦
    (endpointNormalForms E indep).singular_of_normalZero E.frame.toLinearMap E.eqn x hx
  have ru : finrank K U=6 := endpointFramePlane_finrank E.frame
  have uv : ¬U≤V := by
    intro h
    have eq : baseSpace I=U := core.trans (inf_eq_left.mpr h)
    have bad := baseSpace_finrank I;rw [eq,ru,ri] at bad;omega
  have vu : ¬V≤U := by
    intro h
    have eq : baseSpace D=U := hull.trans (sup_eq_left.mpr h)
    have bad := baseSpace_finrank D;rw [eq,ru,rd] at bad;omega
  have on (x) (hx : x∈U⊔V) : eval x (geometric E.F)=0 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [cubicMixedAddition hom,(singU hu).1,(singV hv).1,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,
      show gradientAt (geometric E.F) u=0 from funext (singU hu).2,
      show gradientAt (geometric E.F) v=0 from funext (singV hv).2]
    simp [dot]
  have free : baseSpace I≤U := core ▸ inf_le_left
  have invariant (a) (ha : a∈baseSpace I) (d) (hd : d∈baseSpace D) (x) :
      endpointFreeSlope E (x+d) a=endpointFreeSlope E x a := by
    rw [←endpointFreeSlope_polar E a (free ha),←endpointFreeSlope_polar E a (free ha)]
    exact cubicPolar_twoPlaneCore hom U V (fun _ h ↦ funext (singU h).2)
      (fun _ h ↦ funext (singV h).2) (core ▸ ha) (hull ▸ hd) x
  obtain ⟨π,u,H,onto,ker,span,pol,_,_⟩ := sixQuaternary_corePolars_of_invariance E indep I D ri rd free invariant
  have inside : I≤D := by
    rw [←planeFieldPoints_extension (L:=Alg k) I,←planeFieldPoints_extension (L:=Alg k) D]
    change planeFieldPoints k (baseSpace I)≤planeFieldPoints k (baseSpace D)
    rw [core,hull];exact fun _ hi ↦ (show U≤U⊔V from le_sup_left) hi.1
  obtain ⟨W,disj,sum⟩ := IsModularLattice.exists_disjoint_and_sup_eq inside
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq I W
  rw [sum,disj.eq_bot,finrank_bot,add_zero,ri,rd] at ranks
  let b := finBasisOfFinrankEq k W (show finrank k W=2 by omega)
  obtain ⟨A,c,sy,unit,nz,pencil⟩ := sixQuaternary_gradientBinaryPencil E indep gen U V
    singU singV uv vu on I D W core hull rd sum b
  exact activePolarBinaryModel_of_polars E indep I D W u π H b A c sum onto ker span pol (hull ▸ on) free sy unit nz pencil

/-- The original-field five-plus-two-plus-three presentation, its active
factor and its two-endpoint mask all come from the same moving endpoint.
The cubic, its geometric six-output presentation and its coordinates of
evaluation are preserved. -/
theorem sixQuaternary_movingBinaryModel [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (moved : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    hasActivePolarBinaryModel E := by
  obtain ⟨I,D,W,u,π,H,b,A,c,s,h,p,t,q,v,f,sy,unit,nz,grad⟩ := sixQuaternary_movingBinaryPencil E indep gen moved
  exact activePolarBinaryModel_of_polars E indep I D W u π H b A c s h p t q v f sy unit nz grad

end DimensionGrowth
