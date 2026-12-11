/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilRadicals
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussHessianRank

/-! If the tangent quadric of a normal parameter has rank at least five,
its radical is killed by the full Hessian along the complete affine
fibre. Two independent maximal parameters then make these directions
actual vertices of the original cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n m : ℕ}

/-- The pointwise evaluation identity in the coordinates of a pencil presentation. -/
abbrev evaluationInFrame (P : Pencil k m) (F : Poly k n)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) :=
  ∀ z,eval z F=quad (P.matrix (R z).2) (R z).1+
    dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C

/-- The Hessian bound on the hypersurface extends, in a radical direction
of a rank-at-least-five member, to all tangential coordinates of that fibre. -/
theorem highMember_hessianKernel (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (R : Vec k n →ₗ[k] (Vec k m × Vec k 2))
    (model : P.evaluationInFrame F R) (J : (Vec k m × Vec k 2) →ₗ[k] Vec k n) (right : ∀ z,R (J z)=z)
    {t : Vec k 2} (high : 5≤(P.matrix t).rank) (u : Vec k m) (null : (P.matrix t) *ᵥ u=0) :
    ∀ z : Vec k m,hessian F (J (u,0)) *ᵥ J (z,t)=0 := by
  let L := J.comp (LinearMap.inl k (Vec k m) (Vec k 2))
  have lift (w) : R (L w)=(w,0) := right _
  have sym : (P.matrix t).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  let b (i : Fin m) := eval t (P.b i)
  let c := eval t P.C
  have kill (x : Vec k m) (root : quad (P.matrix t) x+dot b x+c=0) :
      hessian F (L u) *ᵥ J (x,t)=0 := by
    let z := J (x,t)
    let M := hessian F z
    let A := (P.matrix t).mulVecLin.ker.map L
    have eq : R z=(x,t) := right _
    have zero : eval z F=0 := by rw [model,eq]; exact root
    have lower := P.model_radicalHessianRank hom R model L lift z
    rw [eq] at lower
    have bound : (P.matrix t).rank+2*finrank k (A.map M.mulVecLin)≤6 := lower.trans (on z zero)
    have dims : finrank k (A.map M.mulVecLin)=0 := by omega
    have contains : M.mulVecLin (L u)∈A.map M.mulVecLin := Submodule.mem_map_of_mem (Submodule.mem_map_of_mem null)
    rw [cubicHessian_mul_swap hom]
    exact (Submodule.mem_bot k).mp ((Submodule.finrank_eq_zero.mp dims) ▸ contains)
  intro z
  funext i
  let T := (hessian F (L u)).mulVecLin
  let l : Module.Dual k (Vec k m) := (LinearMap.proj i).comp (T.comp L)
  obtain ⟨x,root,same⟩ := affineQuadric_linearLevels _ sym (by omega) b c l z
  have parts (w : Vec k m) : J (w,t)=L w+J (0,t) := by
    change J (w,t)=J (w,0)+J (0,t)
    rw [←map_add]; congr 1; ext <;> simp
  have all := congrFun (kill x root) i
  rw [parts,mulVec_add,Pi.add_apply] at all ⊢
  change T (L x) i + T (J (0,t)) i=0 at all
  change T (L z) i + T (J (0,t)) i=0
  exact (congrArg (· + T (J (0,t)) i) same.symm).trans all

omit [IsAlgClosed k] in
/-- Mixed Hessian pairings read the member selected by the actual normal coordinates. -/
theorem tangentLift_pair (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (model : P.evaluationInFrame F R)
    (J : (Vec k m × Vec k 2) →ₗ[k] Vec k n) (right : ∀ z,R (J z)=z)
    (x : Vec k n) (a b : Vec k m) :
    J (a,0) ⬝ᵥ hessian F x *ᵥ J (b,0)=2*(a ⬝ᵥ (P.matrix (R x).2) *ᵥ b) := by
  have eq := P.model_mixedPolar hom R model x (J (a,0)) (J (b,0))
    (congrArg Prod.snd (right (a,0))) (congrArg Prod.snd (right (b,0)))
  rw [cubicMixedPolar_matrix,show quadricHessian k n (polar F x)=hessian F x from cubicHessianMap_apply hom x,
    right,right] at eq
  exact eq

/-- A high-rank member under small Gauss dimension cannot have a moving
radical. Its kernel equals the common kernel of the entire pencil. -/
theorem highMember_commonKernel (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (R : Vec k n →ₗ[k] (Vec k m × Vec k 2))
    (model : P.evaluationInFrame F R) (J : (Vec k m × Vec k 2) →ₗ[k] Vec k n) (right : ∀ z,R (J z)=z)
    {t : Vec k 2} (high : 5≤(P.matrix t).rank) : (P.matrix t).mulVecLin.ker=P.commonRadical := by
  apply le_antisymm _ (iInf_le _ t)
  intro u hu
  change u∈⨅ s : Vec k 2,(P.matrix s).mulVecLin.ker
  rw [Submodule.mem_iInf]
  intro s
  have kill := P.highMember_hessianKernel hom on R model J right high u hu
  have tangent (a : Vec k m) : hessian F (J (u,0)) *ᵥ J (a,0)=0 := by
    have split : J (a,t)=J (a,0)+J (0,t) := by rw [←map_add]; congr 1; ext <;> simp
    have h := kill a
    rw [split,mulVec_add,kill 0,add_zero] at h
    exact h
  funext i
  let a : Vec k m := Pi.single i 1
  let z := J (0,s)
  have lower := P.tangentLift_pair hom R model J right z a u
  have trans : J (a,0) ⬝ᵥ hessian F z *ᵥ J (u,0)=0 := by
    rw [cubicHessian_mul_swap hom,(hessian_isSymm F _).dotProduct_mulVec_comm,tangent a,dotProduct_zero]
  rw [trans,show R z=(0,s) from right _] at lower
  simpa [a] using (mul_eq_zero.mp lower.symm).resolve_left (by norm_num : (2:k)≠0)

/-- The Hessian bound on the original cubic bounds every member, including
exceptional normal parameters. -/
theorem smallGauss_memberRank (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (model : P.hasModel F) (t : Vec k 2) :
    (P.matrix t).rank≤6 := by
  by_contra! high
  obtain ⟨R,onto,values⟩ := model
  obtain ⟨J,inv⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (v) : R (J v)=v := DFunLike.congr_fun inv _
  let L := J.comp (LinearMap.inl k (Vec k m) (Vec k 2))
  obtain ⟨x,root,_⟩ := affineQuadric_linearLevels (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _))
    (by omega) (fun i ↦ eval t (P.b i)) (eval t P.C) 0 0
  have van : eval (J (x,t)) F=0 := by rw [values,right];exact root
  have bound := (P.model_radicalHessianRank hom R values L (fun w ↦ right (w,0)) (J (x,t))).trans (on _ van)
  simp only [right] at bound
  omega

/-- A high maximal member of the original seven-coordinate pencil has
rank six, with precisely one full vertex direction in its radical. -/
theorem sevenfold_highMember_vertex (P : Pencil k 7) {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (effectiveRank : 8≤effective F)
    (model : P.hasModel F) (minimum : P.minRank 3) (t : Vec k 2) (high : 5≤(P.matrix t).rank) :
    (∃ p : Vec k 2,(P.matrix p).rank=6) ∧
      finrank k P.commonRadical=1 ∧ effective F=8 := by
  obtain ⟨p,q,indep,same,maximal⟩ := P.independentMaximalMembers minimum
  have hp := high.trans (maximal t)
  have hq := hp.trans_eq same
  have cap := P.smallGauss_memberRank hom on model p
  obtain ⟨R,onto,values⟩ := model
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod] : finrank k (Vec k 9)=finrank k (Vec k 7 × Vec k 2))).mpr onto
  let E := LinearEquiv.ofBijective R ⟨inj,onto⟩
  let J := E.symm.toLinearMap
  have right (v) : R (J v)=v := E.apply_symm_apply v
  let L := J.comp (LinearMap.inl k (Vec k 7) (Vec k 2))
  have linj : Function.Injective L := fun u v eq ↦ congrArg Prod.fst (E.symm.injective eq)
  have kerP := P.highMember_commonKernel hom on R values J right hp
  have kerQ := P.highMember_commonKernel hom on R values J right hq
  have sub : P.commonRadical.map L≤(cubicHessianMap F).ker := by
    rintro _ ⟨u,hu,rfl⟩
    have allP := P.highMember_hessianKernel hom on R values J right hp u
      (show u∈(P.matrix p).mulVecLin.ker from kerP.symm ▸ hu)
    have allQ := P.highMember_hessianKernel hom on R values J right hq u
      (show u∈(P.matrix q).mulVecLin.ker from kerQ.symm ▸ hu)
    let f := (hessian F (J (u,0))).mulVecLin.comp J
    have vanish (w : Vec k 7 × Vec k 2) : f w=0 := by
      obtain ⟨a,b,eq⟩ := parameterCoordinates p q indep w.2
      have parts : w=(w.1,p)-(0,p)+a • (0,p)+b • (0,q) := by
        apply Prod.ext
        · simp
        · simpa using eq
      rw [parts,map_add,map_add,map_sub,map_smul,map_smul]
      change f (w.1,p)-f (0,p)+a • f (0,p)+b • f (0,q)=0
      simp only [show ∀ x,f (x,p)=0 from allP,show ∀ x,f (x,q)=0 from allQ,sub_self,smul_zero,add_zero]
    change cubicHessianMap F (L u)=0
    rw [cubicHessianMap_apply hom]
    ext i j
    obtain ⟨w,hw⟩ := E.symm.surjective (Pi.single j 1)
    have test : hessian F (L u) *ᵥ Pi.single j 1=0 := hw ▸ vanish w
    simpa using congrFun test i
  have le := Submodule.finrank_mono sub
  rw [←(Submodule.equivMapOfInjective L linj P.commonRadical).finrank_eq,cubicHessianMap_ker hom] at le
  have dims := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,kerP] at dims
  have full := (vertex_kernel_rank F).2
  have arith {r a v e : ℕ} (maxR : r≤6) (active : 8≤e) (small : a≤v) (d : r+a=7) (original : e+v=9) :
      r=6 ∧ a=1 ∧ e=8 := by omega
  obtain ⟨six,one,eight⟩ := arith cap effectiveRank le dims full
  exact ⟨⟨p,six⟩,one,eight⟩

end DimensionGrowth.Pencil
