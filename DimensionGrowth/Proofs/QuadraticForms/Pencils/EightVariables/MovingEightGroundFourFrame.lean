/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundKernels
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingRawFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! Reconstruct the two moving directions, the transverse hyperplane, and
the binary residual pencil over the field of the original matrices. -/

public noncomputable section
open Matrix Module Submodule
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

private def columns (u v w : Vec k 6) : Vec k 3 →ₗ[k] Vec k 6 where
  toFun a := a 0 • u+a 1 • v+a 2 • w
  map_add' a b := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' b a := by simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

theorem fourFrame_of_kernel_witnesses [NeZero (2:k)] (P : Pencil k 6) (minimum : P.minRank 3)
    (peak : ∃ p,4≤(P.matrix p).rank) (u v : Vec k 6) (ker : (u,v)∈(kernelEquations P.M₀ P.M₁).ker)
    (moving : P.M₀ *ᵥ v≠0) (w : Vec k 6) (nw : w≠0) (common : w∈P.commonRadical) : Nonempty P.FourFrame := by
  let d := P.M₀ *ᵥ v
  let A := k ∙ d
  let W := (columns u v w).range
  change ((P.M₀ *ᵥ u,P.M₁ *ᵥ v),P.M₀ *ᵥ v+P.M₁ *ᵥ u)=0 at ker
  have az : P.M₀ *ᵥ u=0 := congrArg (fun z ↦ z.1.1) ker
  have bz : P.M₁ *ᵥ v=0 := congrArg (fun z ↦ z.1.2) ker
  have mix : d+P.M₁ *ᵥ u=0 := congrArg Prod.snd ker
  have neg : P.M₁ *ᵥ u = -d := eq_neg_of_add_eq_zero_right mix
  have c (t) : P.matrix t *ᵥ w=0 := (show ∀ t : Vec k 2,w∈(P.matrix t).mulVecLin.ker by
    simpa only [Pencil.commonRadical,Submodule.mem_iInf] using common) t
  have aw : P.M₀ *ᵥ w=0 := by simpa [Pencil.matrix] using c ![1,0]
  have bw : P.M₁ *ᵥ w=0 := by simpa [Pencil.matrix] using c ![0,1]
  have first (a) : P.M₀ *ᵥ columns u v w a=a 1 • d := by
    simp [columns,mulVec_add,mulVec_smul,az,aw,d]
  have second (a) : P.M₁ *ᵥ columns u v w a=-(a 0 • d) := by
    simp [columns,mulVec_add,mulVec_smul,bz,bw,neg]
  have inj : Function.Injective (columns u v w) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro a h
    have eq := LinearMap.mem_ker.mp h
    have p : a 1 • d=0 := (first a).symm.trans (by rw [eq,mulVec_zero])
    have q : -(a 0 • d)=0 := (second a).symm.trans (by rw [eq,mulVec_zero])
    have a₁ := (smul_eq_zero.mp p).resolve_right moving
    have a₀ := (smul_eq_zero.mp (neg_eq_zero.mp q)).resolve_right moving
    have a₂ : a 2=0 := (smul_eq_zero.mp (by simpa [columns,a₀,a₁] using eq)).resolve_right nw
    exact funext fun i ↦ by fin_cases i <;> assumption
  have dimW : finrank k W=3 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  have dimA : finrank k A=1 := finrank_span_singleton moving
  have du : u ⬝ᵥ d=0 := P.sym₀.dotProduct_mulVec_comm.trans (by rw [az,dotProduct_zero])
  have dv : v ⬝ᵥ d=0 := by
    have q := P.sym₁.dotProduct_mulVec_comm (x:=v) (y:=u)
    rw [neg,bz,dotProduct_neg,dotProduct_zero,neg_eq_zero] at q
    exact q
  have dw : w ⬝ᵥ d=0 := P.sym₀.dotProduct_mulVec_comm.trans (by rw [aw,dotProduct_zero])
  have inside : W≤coordinateAnnihilator A := by
    rintro _ ⟨a,rfl⟩
    apply (mem_coordinateAnnihilator ..).mpr
    intro x hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [columns,add_dotProduct,smul_dotProduct,dotProduct_smul,du,dv,dw]
  have formula (t : Vec k 2) (a : Vec k 3) :
      P.matrix t *ᵥ columns u v w a=(t 0*a 1-t 1*a 0) • d := by
    simp [Pencil.matrix,add_mulVec,smul_mulVec,first,second,smul_smul,sub_eq_add_neg,add_smul]
  have image (t : Vec k 2) (nt : t≠0) : W.map (P.matrix t).mulVecLin=A := by
    apply le_antisymm
    · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨_,(formula t a).symm⟩
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      obtain ⟨a,one⟩ : ∃ a : Vec k 3,t 0*a 1-t 1*a 0=1 := by
        by_cases nz : t 0=0
        · have live : t 1≠0 := fun zero ↦ nt (funext fun i ↦ by fin_cases i <;> assumption)
          exact ⟨![-(t 1)⁻¹,0,0],by simp [live]⟩
        · exact ⟨![0,(t 0)⁻¹,0],by simp [nz]⟩
      exact ⟨_,(columns u v w).mem_range_self a,(formula t a).trans (by rw [one,one_smul])⟩
  obtain ⟨p,rank⟩ := peak
  exact P.fourFrame_of_crossSpaces minimum p rank W A dimW dimA inside image w common nw
    ⟨![0,0,1],by simp [columns]⟩

/-- An actual frame on the original field follows from a standard frame on
any extension, the minimal member rank and one rank-four ground member. -/
theorem fourFrame_of_tangent_comparison [NeZero (2:k)] {E : Type} [Field E] [Algebra k E] [NeZero (2:E)]
    (P : Pencil k 6) (Q : Pencil E 2) (reg : Q.regular) (minimum : P.minRank 3)
    (peak : ∃ p,4≤(P.matrix p).rank) (r : Vec E 2 ≃ₗ[E] Vec E 2) (e d : Vec E 6 ≃ₗ[E] Vec E 6)
    (mat : let ι := algebraMap k E; ∀ t x,d ((t 0 • P.M₀.map ι+t 1 • P.M₁.map ι) *ᵥ x)=
      tangentMatrix (r t) (Q.matrix (r t)) *ᵥ e x) : Nonempty P.FourFrame := by
  obtain ⟨⟨u,v,ker,moving⟩,w,nw,rad⟩ := ground_kernel_witnesses P Q reg r e d mat
  exact fourFrame_of_kernel_witnesses P minimum peak u v ker moving w nw rad

end DimensionGrowth.MovingEightPair
