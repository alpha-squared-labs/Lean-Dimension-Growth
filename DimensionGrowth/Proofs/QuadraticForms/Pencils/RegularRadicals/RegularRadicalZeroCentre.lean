/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalSingleTransform
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreTransform
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreStationary
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The zero normal barycentre in the count for pencils regular modulo the common radical. The
same open at both endpoints gives a nonzero tangential displacement gradient. Thus only one
nonzero scale can survive the tangential character sum. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
open DimensionGrowth.Pencil.ZeroCentre
open DimensionGrowth.MovingEightZeroCentre
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {N : ℕ}

private def direction (P : Pencil k N) (t : Vec k 2) : Prop :=
  (P.matrix t).mulVecLin.ker=P.commonRadical ∧
    ∃ a∈P.commonRadical,dot (fun i ↦ eval t (P.b i)) a≠0

private theorem direction_smul (P : Pencil k N) (c : k) (nc : c≠0) (t : Vec k 2) :
    direction P (c • t) ↔ direction P t := by
  have ker : (P.matrix (c • t)).mulVecLin.ker=(P.matrix t).mulVecLin.ker := by
    ext x
    simp [LinearMap.mem_ker,Pencil.matrix_smul,nc]
  have outputs : (fun i ↦ eval (c • t) (P.b i))=c^2 • (fun i ↦ eval t (P.b i)) :=
    funext fun i ↦ (P.bquad i).eval_smul c t
  unfold direction
  rw [ker]
  apply and_congr_right
  intro _
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  change ((fun i ↦ eval (c • t) (P.b i)) ⬝ᵥ a≠0) ↔ _
  rw [outputs,smul_dotProduct,smul_eq_mul,mul_ne_zero_iff,and_iff_right (pow_ne_zero _ nc)]
  rfl

private theorem tangentGradient_ne_zero [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k N)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h : Vec k (N+2)) (keep : direction P (back (m:=N) (n:=2) h)) :
    front (m:=N) (n:=2) (gradientAt F h) ≠ 0 := by
  let p := back (m:=N) (n:=2) h
  let d := front (m:=N) (n:=2) h
  obtain ⟨a,ha,live⟩ := keep.2
  have kill : a ∈ (P.matrix p).mulVecLin.ker := keep.1.symm ▸ ha
  change (P.matrix p) *ᵥ a=0 at kill
  have sym : (P.matrix p).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have paired : ((P.matrix p) *ᵥ d) ⬝ᵥ a=0 := by
    rw [dotProduct_comm,sym.dotProduct_mulVec_comm,kill,dotProduct_zero]
  intro gone
  have value := congrArg (· ⬝ᵥ a) ((tangentGradient P hom model h).symm.trans gone)
  change (((2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))) ⬝ᵥ a)=0 ⬝ᵥ a at value
  apply live
  change (fun i ↦ eval p (P.b i)) ⬝ᵥ a=0
  simpa only [add_dotProduct,smul_dotProduct,smul_eq_mul,paired,mul_zero,zero_add,zero_dotProduct] using value

@[expose] def zeroCentrePiece [Fintype k] (ψ : AddChar k ℂ) (F : Poly k (N+2)) (P : Pencil k N)
    (h w : Vec k (N+2)) : ℂ :=
  scalarPiece ψ F P.regularRadicalMask
    (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=N) (n:=2) (x+(r/(b+r)) • h)=0) h w

/-- Both zero-centre endpoints at zero displacement have zero normal
component, where every homogeneous radical output vanishes. -/
theorem zeroCentrePiece_zero [Fintype k] (ψ : AddChar k ℂ) (F : Poly k (N+2))
    (P : Pencil k N) (w : Vec k (N+2)) : zeroCentrePiece ψ F P 0 w=0 := by
  have off (x : Vec k (N+2)) (at0 : back (m:=N) (n:=2) x=0) : x∉P.regularRadicalMask := by
    rintro ⟨_,a,_,live⟩
    have z (i) : eval (0:Vec k 2) (P.b i)=0 := by simpa using (P.bquad i).eval_smul (0:k) 0
    exact live (by simp only [at0,dot,z,zero_mul,sum_const_zero])
  unfold zeroCentrePiece scalarPiece phaseSum
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro r _
  apply sum_eq_zero
  intro x _
  apply ite_eq_right
  rintro ⟨mask,_,at0⟩
  exact off x (by simpa using at0) mask.1

/-- Split by the normal barycentre on the same two masked endpoints. -/
theorem ordinary_split [Fintype k] (ψ : AddChar k ℂ) (F : Poly k (N+2))
    (P : Pencil k N) (h w : Vec k (N+2)) :
    scalarPiece ψ F P.regularRadicalMask (fun _ _ b r ↦ b*r*(b+r)≠0) h w =
      zeroCentrePiece ψ F P h w + scalarPiece ψ F P.regularRadicalMask
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=N) (n:=2) (x+(r/(b+r)) • h)≠0) h w := by
  unfold zeroCentrePiece scalarPiece phaseSum
  rw [←mul_add]
  apply congrArg (_ * ·)
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases zero : back (m:=N) (n:=2) (x+(r/(b+r)) • h)=0 <;> simp [zero]

private def zeroRow (m : ℕ) : Fin 3 → ℝ × ℕ := ![(0,0),((m-2:ℕ),m-1),((m-1:ℕ),m)]

/-- All three zero-centre rows on the effective residue grid. The
largest term has amplitude q^(N-1) and frequency codimension N. -/
theorem zeroCentre_fitsFifth (m : ℕ) (size : 7≤m) : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (F : Poly k (m+2)) (_hom : F.IsHomogeneous 3) (P : Pencil k m),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ zeroCentrePiece ψ F P (front z) (back z)) 2 B := by
  obtain ⟨b,flat⟩ := compatibleScaleSupports m (by omega)
  let d := max ((m+2)+(m+2)+2) b
  refine ⟨((m+2)+(m+2))+Fintype.card (Fin 3)*(((m+2)+(m+2))+d)+Fintype.card (Fin 3),?_⟩
  intro k _ _ _ _ F hom P model ψ nt
  obtain ⟨U,S,cu,du,cs,ds,mid⟩ := flat k F hom
  let V : Fin 3 → Set (Vec (Alg k) ((m+2)+(m+2))) := ![Set.univ,U,S]
  have sets (i) : complexity (V i) d ∧ codimAtLeast (V i) (zeroRow m i).2 := by
    fin_cases i
    · let whole : Chart (Alg k) ((m+2)+(m+2)) := ⟨[],[]⟩
      refine ⟨⟨by dsimp [d]; omega,[whole],by simp [d],by simp [whole,Chart.bounded],by simp [V,whole,Chart.carrier]⟩,?_⟩
      exact Or.inr ⟨Nat.zero_le _,by simp [V,zeroRow,affineDim_univ]⟩
    · exact ⟨cu.enlarge (le_max_right ..),du⟩
    · exact ⟨cs.enlarge (le_max_right ..),ds⟩
  apply fitsFifth_of_finiteSupports (n:=m+2) (b:=d) (zeroRow m) V _ 2
    (fun i ↦ by
      have lo : (7:ℝ)≤m := by exact_mod_cast size
      fin_cases i <;> simp [zeroRow,Nat.cast_sub (show 2≤m by omega),Nat.cast_sub (show 1≤m by omega)] <;> linarith)
    (fun i ↦ by fin_cases i <;> simp [zeroRow] <;> omega)
    (fun i ↦ (sets i).1) (fun i ↦ (sets i).2)
  intro z
  let h := front (m:=m+2) (n:=m+2) z
  let w := back (m:=m+2) (n:=m+2) z
  have zw : Fin.append h w=z := Fin.append_castAdd_natAdd
  let D := front (m:=m) (n:=2) (gradientAt F h)
  let v := front (m:=m) (n:=2) w
  let q := residueSize k
  let A := univ.filter (fun u : k ↦ u≠0)
  have qp : 0≤q := Nat.cast_nonneg _
  let term := scaleTerm ψ F h w
  let G := zeroCentrePiece ψ F P h w
  have formula := zeroPieceOn_formula (by omega) ψ nt hom P model (direction P) (direction_smul P) h w
  change G=(if direction P (back (m:=m) (n:=2) h) then (Fintype.card k:ℂ)^(m-2)*∑ u ∈ A,term u else 0) at formula
  by_cases reg : direction P (back (m:=m) (n:=2) h)
  swap
  · refine ⟨0,Set.mem_univ _,?_⟩
    change ‖G‖≤2*residueSize k^(0:ℝ)
    rw [formula,ite_eq_right reg,norm_zero]
    positivity
  rw [ite_eq_left reg] at formula
  have normG : ‖G‖=q^(m-2)*‖∑ u ∈ A,term u‖ := by rw [formula,norm_mul,norm_pow,Complex.norm_natCast]; rfl
  have isZero (u : k) (bad : v+u • D≠0) : term u=0 := ite_eq_right bad
  have active (u : k) (good : v+u • D=0) :
      ‖term u‖=‖punctured ψ (-(2*u*eval h F+dot w h)) 0 1‖ := by
    change ‖scaleTerm ψ F h w u‖=_
    rw [scaleTerm,ite_eq_left good,norm_mul,AddChar.norm_apply,one_mul]
  have termBound (u : k) : ‖term u‖≤q := by
    by_cases good : v+u • D=0
    · rw [active u good]; exact punctured_le .. 
    · rw [isZero u good,norm_zero]; exact qp
  have vanishRow (e : G=0) : ∃ i,geomGrid (V i) z ∧ ‖G‖≤2*q^(zeroRow m i).1 := by
    refine ⟨0,Set.mem_univ _,?_⟩
    simp [e,zeroRow]
  have nzD : D≠0 := tangentGradient_ne_zero P hom model h reg
  by_cases one : ∃ u∈A,v+u • D=0
  swap
  · have vanish : ∑ u ∈ A,term u=0 := sum_eq_zero fun u hu ↦ isZero u (fun ok ↦ one ⟨u,hu,ok⟩)
    apply vanishRow
    exact norm_eq_zero.mp (by rw [normG,vanish,norm_zero,mul_zero])
  obtain ⟨u,hu,comp⟩ := one
  have sumEq : ∑ a ∈ A,term a=term u := sum_eq_single u
    (fun a _ ne ↦ isZero a (fun ok ↦ ne (smul_left_injective k nzD (add_left_cancel (ok.trans comp.symm)))))
    (fun no ↦ False.elim (no hu))
  rw [sumEq] at normG
  obtain ⟨compatible,flat⟩ := mid h w u comp
  rw [zw] at compatible flat
  by_cases flatRatio : 2*u*eval h F+dot w h=0
  · refine ⟨2,flat flatRatio,?_⟩
    change ‖G‖≤2*q^((m-1 : ℕ):ℝ)
    rw [normG,Real.rpow_natCast]
    calc
      _ ≤ q^(m-2)*q := mul_le_mul_of_nonneg_left (termBound u) (pow_nonneg qp _)
      _ = q^(m-1) := by rw [←pow_succ,show m-2+1=m-1 by omega]
      _ ≤ 2*q^(m-1) := by linarith [pow_nonneg qp (m-1)]
  refine ⟨1,compatible,?_⟩
  change ‖G‖≤2*q^((m-2 : ℕ):ℝ)
  rw [normG,active u comp,Real.rpow_natCast,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (punctured_nonzero ψ nt (neg_ne_zero.mpr flatRatio) 0 1) (pow_nonneg qp _)

end DimensionGrowth.RegularRadical
