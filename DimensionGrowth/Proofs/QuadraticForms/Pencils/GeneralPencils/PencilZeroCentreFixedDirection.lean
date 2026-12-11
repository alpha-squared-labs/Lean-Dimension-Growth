/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.GroundRankTwoPencilDisplacements
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SymmetricPrincipalMinor
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreStrata
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! On one fixed binary displacement line, the stationary shift and the
last normal frequency satisfy independent linear equations on the original
field. This saves one further dimension at rank four. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open MovingRadical Pencil.ZeroCentre

private theorem fixedDirectionSupport {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] {m : ℕ}
    (P : Pencil k m) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (s : Vec k 2) (ns : s≠0) :
    ∃ Z : Submodule k (Vec k ((m+2)+(m+2))),finrank k Z + (P.matrix s).rank ≤ m+2 ∧
      ∀ (h w : Vec k (m+2)) (c : k),c≠0 → back h=c • s → front (m:=m) (n:=2) w=0 →
      front (m:=m) (n:=2) (gradientAt F h)=0 → dot w h=0 → Fin.append h w∈Z := by
  let A := P.matrix s
  let b : Vec k m := fun i ↦ eval s (P.b i)
  let lin := (((2:k) • A.mulVecLin).coprod ((LinearMap.id (R:=k) (M:=k)).smulRight b))
  let W := (dotProductEquiv k (Fin 2) s).ker
  have wk : finrank k W+1=2 := by
    simpa only [finrank_fin_fun] using Module.Dual.finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv k (Fin 2)).map_ne_zero_iff.mpr ns)
  have ran : A.mulVecLin.range≤lin.range := by
    rintro _ ⟨v,rfl⟩
    refine ⟨((2:k)⁻¹ • v,0),?_⟩
    change (2:k) • (A.mulVecLin ((2:k)⁻¹ • v))+(0:k) • b=A.mulVecLin v
    rw [zero_smul,add_zero,map_smul,smul_smul,mul_inv_cancel₀ (NeZero.ne (2:k)),one_smul]
  have rc := Submodule.finrank_mono ran
  rw [finrank_range_mulVecLin] at rc
  have dims := lin.finrank_range_add_finrank_ker
  rw [finrank_prod,finrank_fin_fun,finrank_self] at dims
  let e := splitEndpointCoordinates k m 2
  let f := splitEndpointCoordinates k (m+2) (m+2)
  let H := e.symm.toLinearMap.comp ((LinearMap.id (R:=k) (M:=Vec k m)).prodMap
    ((LinearMap.id (R:=k) (M:=k)).smulRight s))
  let K := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k m) (Vec k 2))
  let J := (f.symm.toLinearMap.comp (H.prodMap K)).comp (lin.ker.subtype.prodMap W.subtype)
  have j := J.finrank_range_le
  rw [finrank_prod] at j
  refine ⟨J.range,?_,?_⟩
  · change finrank k J.range+A.rank≤m+2
    omega
  intro h w c nc ray v0 stat flat
  let d := front (m:=m) (n:=2) h
  let l := back (m:=m) (n:=2) w
  have d0 : (d,c)∈lin.ker := by
    have val := (tangentGradient P hom model h).symm.trans stat
    rw [ray,P.matrix_smul,smul_mulVec,show (fun i ↦ eval (c • s) (P.b i))=c^2 • b from
      funext fun i ↦ (P.bquad i).eval_smul c s] at val
    change (2:k) • (c • (A *ᵥ d))+c^2 • b=0 at val
    rw [smul_comm (2:k) c,pow_two,←smul_smul,←smul_add,smul_eq_zero,or_iff_right nc] at val
    exact val
  have orth : l∈W := by
    have wh := dot_append w d (back (m:=m) (n:=2) h)
    rw [show Fin.append d (back (m:=m) (n:=2) h)=h from Fin.append_castAdd_natAdd,flat,v0] at wh
    change 0=(0:Vec k m) ⬝ᵥ d+l ⬝ᵥ back (m:=m) h at wh
    rw [zero_dotProduct,zero_add,ray,dotProduct_smul,smul_eq_mul] at wh
    change s ⬝ᵥ l=0
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp wh.symm).resolve_left nc
  refine ⟨(⟨(d,c),d0⟩,⟨l,orth⟩),?_⟩
  change Fin.append (Fin.append d (c • s)) (Fin.append 0 l)=Fin.append h w
  rw [←ray,←v0,show Fin.append d (back (m:=m) (n:=2) h)=h from Fin.append_castAdd_natAdd,
    show Fin.append (front (m:=m) (n:=2) w) l=w from Fin.append_castAdd_natAdd]

/-- A radial endpoint set supported on one nonzero displacement line only
requires rank four on that line for the whole fifth-scale zero-centre table. -/
theorem pencilZeroCentre_fixedDirection (m : ℕ) (seven : 7≤m) : ∃ B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], 3≤Fintype.card k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (s : Vec k 2),s≠0 → 4≤(P.matrix s).rank →
    ∀ (M : Vec k 2 → Prop),(∀ (c : k),c≠0 → ∀ t,M (c • t) ↔ M t) →
    (∀ t,M t → ∃ c : k,c≠0 ∧ t=c • s) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=m+2) (fun z ↦ zeroOn ψ F M (front z) (back z)) 5 B := by
  obtain ⟨a,supports⟩ := stationaryFrequencySupports m
  obtain ⟨b,nonstat⟩ := nonstationaryZero_fitsFifth m seven
  let n := m+2
  let d := max a ((n+n)+(n+n+1)+1)
  refine ⟨b+((n+n)+d+3),?_⟩
  intro k _ _ _ _ card P F hom model s ns four M radial line ψ nt
  let rank := (P.matrix s).rank
  obtain ⟨I,_⟩ := symmetric_principalMinor (P.matrix s) ((P.sym₀.smul _).add (P.sym₁.smul _)) rank rfl
  obtain ⟨V,_,cv,dv,_,_,hit⟩ := supports k card P F hom model rank (by dsimp [rank];omega) I
  obtain ⟨Z,dz,zmem⟩ := fixedDirectionSupport P hom model s ns
  let S := baseSpace Z
  have cs : complexity (S : Set (Vec (Alg k) (n+n))) d := (quadricZeroCentre_linearSpace_complexity S).enlarge (le_max_right a ((n+n)+(n+n+1)+1))
  have ds : codimAtLeast (S : Set (Vec (Alg k) (n+n))) (m+6) := Or.inr ⟨by dsimp [n];omega,by
    rw [subspace_affineDim,show finrank (Alg k) S=finrank k Z from baseSpace_finrank Z]
    exact_mod_cast (show finrank k Z≤(m+2)+(m+2)-(m+6) by omega)⟩
  let grad (z : Vec k (n+n)) := front (m:=m) (n:=2) (gradientAt F (front z))
  let G (z : Vec k (n+n)) := zeroOn ψ F M (front z) (back z)
  let T (z : Vec k (n+n)) := if grad z=0 then G z else 0
  let q := residueSize k
  have qp : 0≤q := Nat.cast_nonneg _
  have bounds (z : Vec k (n+n)) : (¬geomGrid V z → T z=0) ∧ ‖T z‖≤3*q^m ∧
      (¬geomGrid (S : Set (Vec (Alg k) (n+n))) z → ‖T z‖≤3*q^(m-1)) := by
    let h := front (m:=n) (n:=n) z
    let w := back (m:=n) (n:=n) z
    have hw : Fin.append h w=z := Fin.append_castAdd_natAdd
    have vanish (zero : T z=0) : _ := And.intro (fun (_ : ¬geomGrid V z) ↦ zero) (And.intro
      (show ‖T z‖≤3*q^m by rw [zero,norm_zero];positivity) (fun (_ : ¬geomGrid (S : Set (Vec (Alg k) (n+n))) z) ↦
        (show ‖T z‖≤3*q^(m-1) by rw [zero,norm_zero];positivity)))
    by_cases stat : grad z=0
    swap
    · exact vanish (ite_eq_right stat)
    have formula := zeroPieceOn_formula (by omega : 2≤m) ψ nt hom P model M radial h w
    by_cases on : M (back (m:=m) (n:=2) h)
    swap
    · exact vanish ((ite_eq_left stat).trans (formula.trans (ite_eq_right on)))
    let u := ∑ c∈univ.filter (fun c : k ↦ c≠0),scaleTerm ψ F h w c
    have eq : T z=(Fintype.card k:ℂ)^(m-2)*u := (ite_eq_left stat).trans (formula.trans (ite_eq_left on))
    obtain ⟨off,cap,ord⟩ := stationaryScaleSum ψ nt F h w stat
    by_cases w0 : front (m:=m) (n:=2) w=0
    swap
    · exact vanish (eq.trans (mul_eq_zero_of_right _ (off w0)))
    obtain ⟨c,nc,ray⟩ := line _ on
    have top (flat : dot w h=0) : geomGrid (S : Set (Vec (Alg k) (n+n))) z := by
      rw [←hw]
      exact Submodule.subset_span ⟨_,zmem h w c nc ray w0 stat flat,rfl⟩
    have val : ‖T z‖=q^(m-2)*‖u‖ := by rw [eq,norm_mul,norm_pow,Complex.norm_natCast];rfl
    refine ⟨fun no ↦ (no (hw ▸ (hit h w w0).1)).elim,?_,?_⟩
    · rw [val]
      calc _ ≤ q^(m-2)*q^2 := mul_le_mul_of_nonneg_left cap (pow_nonneg qp _)
           _ = q^m := by rw [←pow_add,show m-2+2=m by omega]
           _ ≤ 3*q^m := by linarith [pow_nonneg qp m]
    intro away
    rw [val]
    calc _ ≤ q^(m-2)*(3*q) := mul_le_mul_of_nonneg_left (ord (fun flat ↦ away (top flat))) (pow_nonneg qp _)
         _ = 3*q^(m-1) := by rw [show m-1=m-2+1 by omega,pow_succ];ring
  have stationary : fitsFifth T 3 ((n+n)+d+3) := by
    have width : (7:ℝ)≤m := by exact_mod_cast seven
    apply fitsFifth_twoSupports (n:=m+2) ((m-1:ℕ),m) (m,m+6) 3 (by norm_num) (by simp;omega) (by simp)
      (by push_cast;linarith) (by simp [Nat.cast_sub (by omega : 1≤m)];linarith) (by push_cast;linarith)
      V (S : Set (Vec (Alg k) (n+n))) T (cv.enlarge (le_max_left ..)) dv cs ds
    · intro z;simpa only [Real.rpow_natCast] using (bounds z).2.1
    · intro z hz;simpa only [Real.rpow_natCast] using (bounds z).2.2 hz
    · exact fun z ↦ (bounds z).1
  have sum := fitsFifth_add (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤3) (nonstat k F hom P model M radial ψ nt) stationary
  convert sum using 1
  · funext z
    by_cases st : grad z=0 <;> simp only [show front (m:=m) (n:=2) (gradientAt F (front z))=grad z from rfl,T,G,st,ite_true,ite_false,add_zero,zero_add]
  · norm_num

end DimensionGrowth
