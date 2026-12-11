/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroTwistSize
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The inverse coordinate gives the graph of a unique value on the open
two-endpoint incidence. Both the dimension and separation by the actual
endpoint twists are preserved on this graph. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneBaseNonzero
variable {k : Type} [Field k] {m d : ℕ}

def incidenceModel (k : Type) [Field k] (m : ℕ) : NormalForms k (m+1) (m+1) :=
  planeBase_centreOutputs (0:Poly k m) (isHomogeneous_zero _ _ _)

theorem keep_iff (p v x : Vec k (m+1)) (b r : k) :
    planeBase_nonzeroKeep p v x b r ↔
      Fin.append x ![b,r]∈nonzeroCentreEndpointFiber (incidenceModel k m) p v := by
  let M := incidenceModel k m
  let z := Fin.append x ![b,r]
  have read (u : Vec k (m+1)) : M.mapValue u=u 0 • u := planeBase_centreOutputs_value .. 
  have low (u : Vec k (m+1)) : M.mapValue u=0 ↔ u 0=0 := by
    rw [read,smul_eq_zero]
    exact ⟨fun h ↦ h.elim id (fun eq ↦ congrFun eq 0),Or.inl⟩
  have head : front z=x := funext (Fin.append_left _ _)
  have tailEq : back z=(![b,r] : Vec k 2) := funext (Fin.append_right _ _)
  have root : z∈twoEndpointFiber M p v ↔ b*r*(b+r)≠0 ∧ x 0≠0 ∧ (x+p) 0≠0 ∧
      b • (x 0 • x)+r • ((x+p) 0 • (x+p))= -v := by
    simp only [twoEndpointFiber,Set.mem_ofPred_eq,head,tailEq,Matrix.cons_val_zero,Matrix.cons_val_one,ne_eq,low]
    rw [read,read]
  have centre (good : b*r*(b+r)≠0) :
      (x+(r/(b+r)) • p) 0≠0 ↔ b*x 0+r*(x+p) 0≠0 := by
    have ns : b+r≠0 := right_ne_zero_of_mul good
    have eq : b*x 0+r*(x+p) 0=(b+r)*(x+(r/(b+r)) • p) 0 := by
      change _+r*(x 0+p 0)=(b+r)*(x 0+r/(b+r)*p 0)
      field_simp
      ring
    rw [eq,mul_ne_zero_iff];simp [ns]
  have cut (on : z∈twoEndpointFiber M p v) : z∈nonzeroCentreEndpointFiber M p v ↔ b*x 0+r*(x+p) 0≠0 := by
    have mark := planeBase_nonzeroCentreMask M (LinearMap.proj 0) (LinearEquiv.refl k _) read p v on
    simpa only [head,tailEq,Matrix.cons_val_zero,Matrix.cons_val_one,LinearMap.proj_apply] using
      mark.trans (by simpa only [head,tailEq,Matrix.cons_val_zero,Matrix.cons_val_one,LinearMap.proj_apply] using (centre (root.mp on).1))
  constructor
  · intro h
    have on := root.mpr ⟨h.1.2.1,h.1.1.1,h.1.1.2,h.2⟩
    exact (cut on).mpr h.1.2.2
  · intro h
    obtain ⟨good,left,right,frequency⟩ := root.mp h.1
    exact ⟨⟨⟨left,right⟩,good,(cut h.1).mp h⟩,frequency⟩

/-- A field-valued point on the polynomial chart is specified by the
original masks and a uniquely determined inverse of the centre coefficient. -/
theorem valuesCriterion {K : Type} [Field K] (η : k →+* K) (G : Mat k d) (P : Poly k (m+1))
    (z : Vec K (Base m d)) (q : Vec K (Fibre m)) :
    let p : Vec K (m+1) := front (n:=m+1) (front (n:=d+d) z)
    let v : Vec K (m+1) := back (m:=m+1) (front (n:=d+d) z)
    let s : Vec K ((m+1)+2) := front (n:=1) q
    let x : Vec K (m+1) := front (n:=2) s
    let a : Vec K 2 := back (m:=m+1) s
    let j := back (m:=(m+1)+2) q 0
    let V := values η G P z q
    (V.equation=0 ∧ V.inverse=0 ∧ V.openMask≠0) ↔
      planeBase_nonzeroKeep p v x (a 0) (a 1) ∧ j=(a 0*x 0+a 1*(x+p) 0)⁻¹ := by
  intro p v s x a j V
  let b := a 0
  let r := a 1
  let c := b*x 0+r*(x+p) 0
  have eqs : V.equation=0 ↔ b • (x 0 • x)+r • ((x+p) 0 • (x+p))= -v := by
    change (fun i ↦ b*(x 0*x i)+r*((x+p) 0*(x+p) i)+v i)=(0:Vec K (m+1)) ↔ _
    simp only [funext_iff,Pi.zero_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,add_eq_zero_iff_eq_neg]
  have masks : V.openMask≠0 ↔ (b*r*(b+r)≠0 ∧ x 0≠0 ∧ (x+p) 0≠0) := by
    change b*r*(b+r)*x 0*(x+p) 0≠0 ↔ _
    simp only [mul_ne_zero_iff];tauto
  have inv : V.inverse=0 ↔ c≠0 ∧ j=c⁻¹ := by
    change j*c-1=0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro eq
      have nz : c≠0 := fun zero ↦ one_ne_zero (eq.symm.trans (zero ▸ mul_zero j))
      exact ⟨nz,by apply (mul_left_inj' nz).mp;rw [eq,inv_mul_cancel₀ nz]⟩
    · rintro ⟨nz,eq⟩;rw [eq,inv_mul_cancel₀ nz]
  rw [eqs,masks,inv]
  change _ ↔ (((x 0≠0 ∧ (x+p) 0≠0) ∧ b*r*(b+r)≠0 ∧ c≠0) ∧ _) ∧ j=c⁻¹
  tauto

private theorem fibreSize {n p o B : ℕ} (T : Twists k p n o) (size : T.size B) (z : Vec (Alg k) p) :
    complexity (T.domain z) B := by
  have imp := size.2.2.2.1.1
  have slice := complexity.fibre imp (Fin.append z (0:Vec (Alg k) o))
  have same : {s : Vec (Alg k) n | Fin.append (Fin.append z (0:Vec (Alg k) o)) s∈joint T.family.domain}=T.domain z := by
    ext s
    change (fun i ↦ Fin.append (Fin.append z (0:Vec (Alg k) o)) s (i.natAdd (p+o)))∈
      T.domain (fun i ↦ Fin.append (Fin.append z (0:Vec (Alg k) o)) s ((i.castAdd o).castAdd n)) ↔ _
    simp only [Fin.append_right,Fin.append_left]
  exact same ▸ slice

set_option maxHeartbeats 650000 in
theorem twistGeometry (G : Mat k d) (P : Poly k (m+1)) (hom : P.IsHomogeneous 3) :
    (∀ z,dimAtMost ((twists G P).domain z) 2) ∧ (twists G P).finiteFibres := by
  let K := Alg k
  let η := algebraMap k K
  let T := twists G P
  let M := incidenceModel K m
  have size := (bounded m d).choose_spec k G P hom
  have mem (z : Vec K (Base m d)) (q : Vec K (Fibre m)) := valuesCriterion η G P z q
  have src (z : Vec K (Base m d)) {u : Vec K (Fibre m)} (on : u∈T.domain z) :
      front (n:=1) u∈nonzeroCentreEndpointFiber M (front (n:=m+1) (front (n:=d+d) z))
        (back (m:=m+1) (front (n:=d+d) z)) := by
    have chosen := (keep_iff ..).mp ((mem z u).mp on).1
    let s : Vec K ((m+1)+2) := front (m:=(m+1)+2) (n:=1) u
    have scalar : (![back (m:=m+1) (n:=2) s 0,back (m:=m+1) (n:=2) s 1] : Vec K 2)=back (m:=m+1) (n:=2) s := by funext i;fin_cases i <;> rfl
    rw [scalar,show Fin.append (front (n:=2) s) (back (m:=m+1) s)=s from Fin.append_castAdd_natAdd] at chosen
    exact chosen
  have unique (z : Vec K (Base m d)) {u w : Vec K (Fibre m)} (hu : u∈T.domain z) (hw : w∈T.domain z)
      (first : front (n:=1) u=front (n:=1) w) : u=w := by
    have tails : back (m:=(m+1)+2) u=back (m:=(m+1)+2) w := by
      funext i
      have au := ((mem z u).mp hu).2
      have aw := ((mem z w).mp hw).2
      rw [first] at au
      exact Subsingleton.elim i 0 ▸ au.trans aw.symm
    calc u = Fin.append (front (n:=1) u) (back (m:=(m+1)+2) u) := Fin.append_castAdd_natAdd.symm
         _ = w := by rw [first,tails];exact Fin.append_castAdd_natAdd
  constructor
  · intro z
    have geom := planeBase_blockCentreGeometry (0 : Poly K m) (isHomogeneous_zero _ _ _)
      (front (n:=m+1) (front (n:=d+d) z)) (back (m:=m+1) (front (n:=d+d) z))
    apply incidence_dimension_over_head (d:=0) (a:=2) (T.domain z) (fibreSize T size z) _ geom.1 (fun s hs ↦ src z hs)
    intro s
    apply dimAtMost_zero_of_finite
    apply Set.Subsingleton.finite
    intro u hu w hw
    have head (q : Vec K 1) : front (Fin.append s q)=s := funext (Fin.append_left _ _)
    have eq := unique z hu hw ((head u).trans (head w).symm)
    exact funext fun i ↦ (Fin.append_right s u i).symm.trans ((congrFun eq (i.natAdd _)).trans (Fin.append_right s w i))
  · intro z y
    apply Set.Subsingleton.finite
    rintro u ⟨hu,outu⟩ w ⟨hw,outw⟩
    apply unique z hu hw
    have ee : T.D z u=T.D z w := (show T.D z u=y from outu).trans (show T.D z w=y from outw).symm
    have read (s : Vec K (Fibre m)) : T.D z s=(values η G P z s).outputs := by
      let V := polynomials G P
      have exacts := congrArg Values.outputs (polynomials_eval η G P z s)
      funext i
      change eval _ (geometric (V.outputs i))=_
      rw [geometric,eval_map]
      exact congrFun exacts i
    rw [read,read] at ee
    let p : Vec K (m+1) := front (n:=m+1) (front (n:=d+d) z)
    let v : Vec K (m+1) := back (m:=m+1) (front (n:=d+d) z)
    let out (x : Vec K ((m+1)+2)) := ((back x 1) • M.mapValue (front x+p),front (n:=2) x)
    have decoded (s : Vec K (Fibre m)) : splitEndpointCoordinates K (m+1) (m+1) (values η G P z s).outputs=
        out (front (n:=1) s) := by
      let x := front (m:=m+1) (n:=2) (front (m:=(m+1)+2) (n:=1) s)
      let r := back (m:=m+1) (n:=2) (front (m:=(m+1)+2) (n:=1) s) 1
      have raw : M.mapValue (x+p)=(x+p) 0 • (x+p) := planeBase_centreOutputs_value ..
      change (front (Fin.append (fun i ↦ r*((x+p) 0*(x+p) i)) x),back (Fin.append (fun i ↦ r*((x+p) 0*(x+p) i)) x))=
        (r • M.mapValue (x+p),x)
      rw [raw]
      apply Prod.ext <;> funext i
      · exact Fin.append_left (fun t : Fin (m+1) ↦ r*((x+p) 0*(x+p) t)) x i
      · exact Fin.append_right (fun t : Fin (m+1) ↦ r*((x+p) 0*(x+p) t)) x i
    exact (twoEndpointFiber_injOn M p v) (src z hu).1 (src z hw).1 ((decoded u).symm.trans
      ((congrArg (splitEndpointCoordinates K (m+1) (m+1)) ee).trans (decoded w)))

end DimensionGrowth.PlaneBaseNonzero
