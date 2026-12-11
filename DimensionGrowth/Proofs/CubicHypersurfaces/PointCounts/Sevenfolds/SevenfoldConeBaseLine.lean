/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalConeReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext

/-! In the remaining quadric-cone case the infinite base is the whole
projective line cut out by the two Veronese factors. In particular the
fourth quadric has zero restriction to that line. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f : ℕ}

/-- Infinitely many simultaneous projective zeros on a fixed line
force the restrictions of every output quadric to vanish identically. -/
theorem normalForms_infiniteBaseOnLine (M : NormalForms k n f) (infinite : M.base.Infinite)
    (W : Submodule k (Vec k n)) (two : finrank k W=2) (inside : M.base⊆linearPoints W) :
    M.base=linearPoints W ∧ ∀ x∈W,M.mapValue x=0 := by
  classical
  let e := (Module.finBasisOfFinrankEq k W two).equivFun
  let L := W.subtype.comp e.symm.toLinearMap
  have inj : Function.Injective L := Subtype.val_injective.comp e.symm.injective
  have vanish (i : Fin f) : linearPullback L (M.outputs i)=0 := by
    let Q := linearPullback L (M.outputs i)
    by_contra nonzero
    obtain ⟨finite,_⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0)
      (homogeneous_linearPullback L (M.quadratic i)) nonzero (by decide))
    rw [idealPoints_span_form] at finite
    apply infinite ((finite.image (Projectivization.map L inj)).subset ?_)
    intro p hp
    let w : W := ⟨p.rep,inside hp⟩
    let x := e w
    have restore : L x=p.rep := congrArg Subtype.val (e.symm_apply_apply w)
    have nz : x≠0 := fun zero ↦ p.rep_ne_zero (restore.symm.trans (zero ▸ L.map_zero))
    let q := Projectivization.mk k x nz
    obtain ⟨u,rep⟩ := Projectivization.exists_smul_eq_mk_rep k x nz
    have inQ : q∈hypersurface Q := by
      change eval q.rep Q=0
      rw [←(show (u:k) • x=q.rep from rep),(homogeneous_linearPullback L (M.quadratic i)).eval_smul,
        eval_linearPullback,restore,show eval p.rep (M.outputs i)=0 from congrFun hp i,mul_zero]
    refine ⟨q,inQ,?_⟩
    rw [Projectivization.map_mk]
    exact (show Projectivization.mk k (L x) _=Projectivization.mk k p.rep p.rep_ne_zero by congr 1).trans p.mk_rep
  have all (x) (hx : x∈W) : M.mapValue x=0 := by
    let w : W := ⟨x,hx⟩
    have restore : L (e w)=x := congrArg Subtype.val (e.symm_apply_apply w)
    funext i
    have test := congrArg (eval (e w)) (vanish i)
    rwa [eval_linearPullback,restore,map_zero] at test
  exact ⟨Set.Subset.antisymm inside (fun p hp ↦ all p.rep hp),all⟩

/-- The two linear factors defining the three Veronese coordinates
are independent. The fourth output has no pure quadratic part in
their common kernel. -/
theorem quaternaryNormal_coneBaseLine [Infinite k] (M : NormalForms k 4 4) (infinite : M.base.Infinite)
    (r : k) (nr : r≠0) {a b : Poly k 4} (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1)
    (q₀ : M.outputs 0=C r*a^2) (q₁ : M.outputs 1=C r*a*b) (q₃ : M.outputs 3=C r*b^2) :
    ∃ B : Matrix (Fin 2) (Fin 4) k,B.rank=2 ∧
      M.outputs 0=C r*(linForm (B 0))^2 ∧ M.outputs 1=C r*linForm (B 0)*linForm (B 1) ∧
      M.outputs 3=C r*(linForm (B 1))^2 ∧ M.base=linearPoints B.mulVecLin.ker ∧
      ∀ x∈B.mulVecLin.ker,M.mapValue x=0 := by
  obtain ⟨u,rfl⟩ := homogeneous_one ha
  obtain ⟨v,rfl⟩ := homogeneous_one hb
  let B : Matrix (Fin 2) (Fin 4) k := ![u,v]
  have linInd : LinearIndependent k B.row := by
    refine linearIndependent_fin2.mpr ⟨?_,?_⟩
    · intro zero
      change v=0 at zero
      exact M.independent.ne_zero 3 (by simp [q₃,zero,linForm])
    · intro c dep
      change c • v=u at dep
      have scaled : linForm u=C c*linForm v := MvPolynomial.funext (fun x ↦ by
        rw [←dep,map_mul,eval_C]
        simp [linForm,Finset.mul_sum,mul_assoc])
      have eq : c • M.outputs 3=M.outputs 1 := by rw [q₃,q₁,scaled,smul_eq_C_mul]; ring
      have ind := M.independent.notMem_span_image (s:={(3:Fin 4)}) (x:=1) (by decide)
      rw [Set.image_singleton] at ind
      exact ind (Submodule.mem_span_singleton.mpr ⟨c,eq⟩)
  have rank : B.rank=2 := B.finrank_span_range_row.symm.trans ((finrank_span_eq_card linInd).trans (Fintype.card_fin _))
  let W := B.mulVecLin.ker
  have dim := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,rank,finrank_fin_fun] at dim
  have two : finrank k W=2 := Nat.add_left_cancel (show 2+finrank k W=2+2 from dim)
  have inc : M.base⊆linearPoints W := by
    intro p hp
    have x := congrFun hp 0
    have y := congrFun hp 3
    change eval p.rep (M.outputs 0)=0 at x
    change eval p.rep (M.outputs 3)=0 at y
    rw [q₀,map_mul,eval_C,map_pow] at x
    rw [q₃,map_mul,eval_C,map_pow] at y
    have test (z : Vec k 4) (h : r*(eval p.rep (linForm z))^2=0) : z ⬝ᵥ p.rep=0 := by
      have eq : eval p.rep (linForm z)=0 := by
        by_contra ne
        exact mul_ne_zero nr (pow_ne_zero _ ne) h
      simpa [linForm,dotProduct] using eq
    change B*ᵥp.rep=0
    funext i; fin_cases i
    · exact test u x
    · exact test v y
  obtain ⟨line,each⟩ := normalForms_infiniteBaseOnLine M infinite W two inc
  exact ⟨B,rank,q₀,q₁,q₃,line,each⟩

end DimensionGrowth
