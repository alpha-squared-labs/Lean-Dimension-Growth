/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTopDisplacement
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import Mathlib.Tactic.ComputeDegree
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The regular-centre top-group necessary conditions cut a uniformly
bounded chart of codimension six in the original sixteen coordinates. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k]

/-- The direction combining the two gradient terms in the top-group
linear frequency equation at the regular parameter t. -/
def topDirection (P : Pencil k 6) (t : Vec k 2) : Vec k 8 :=
  Fin.append (-(2:k)⁻¹ • ((P.matrix t)⁻¹ *ᵥ (fun j ↦ eval t (P.b j)))) t

private theorem direction_pairing [NeZero (2:k)] (P : Pencil k 6) (t : Vec k 2) (w : Vec k 8) :
    2*dot w (topDirection P t)=2*dot (back (m:=6) (n:=2) w) t-
      dot (fun j ↦ eval t (P.b j)) ((P.matrix t)⁻¹ *ᵥ (front (m:=6) (n:=2) w)) := by
  let b : Vec k 6 := fun j ↦ eval t (P.b j)
  let A := (P.matrix t)⁻¹
  have sym : A.IsSymm := ((P.sym₀.smul (t 0)).add (P.sym₁.smul (t 1))).inv
  rw [topDirection,dot_append (s:=6) (b:=2)]
  change 2*(front (n:=2) w ⬝ᵥ (-(2:k)⁻¹ • (A *ᵥ b))+_) = _ - b ⬝ᵥ A *ᵥ _
  rw [dotProduct_smul,smul_eq_mul,sym.dotProduct_mulVec_comm (x:=front (n:=2) w)]
  field_simp [NeZero.ne (2:k)]
  ring

def topShiftChart (P : Pencil k 6) (F : Poly k 8) (t u : Vec k 2) : Chart k 8 :=
  ⟨[polar F (topDirection P t),polar F (topDirection P u)],[]⟩

def topFrequencyChart (P : Pencil k 6) (t u : Vec k 2) : Chart k 8 :=
  let H (s : Vec k 2) := rename (Fin.castAdd 2) (flagFrameQuadric (P.matrix s)⁻¹)
  ⟨[H t,H u,linForm (topDirection P t),linForm (topDirection P u)],[]⟩

private theorem frequency_mem (P : Pencil k 6) (t u : Vec k 2) (w : Vec k 8) :
    w∈(topFrequencyChart P t u).carrier ↔
      (quad (P.matrix t)⁻¹ (front (n:=2) w)=0 ∧ quad (P.matrix u)⁻¹ (front (n:=2) w)=0) ∧
      (dot w (topDirection P t)=0 ∧ dot w (topDirection P u)=0) := by
  have eq (r : Vec k 8) : eval w (linForm r)=dot w r := by rw [show eval w (linForm r)=dot r w by simp [linForm,dot]]; exact dotProduct_comm .. 
  simp [topFrequencyChart,Chart.carrier,eval_rename,flagFrameQuadric_eval,eq,Function.comp_def,and_assoc]
  rfl

private theorem shift_mem (P : Pencil k 6) (F : Poly k 8) (t u : Vec k 2) (h : Vec k 8) :
    h∈(topShiftChart P F t u).carrier ↔ eval h (polar F (topDirection P t))=0 ∧
      eval h (polar F (topDirection P u))=0 := by simp [topShiftChart,Chart.carrier]

/-- The support of the dense top-group scales. All six equations have
degree at most two for every pencil and shift. -/
def topRegularChart (P : Pencil k 6) (F : Poly k 8) (t u : Vec k 2) : Chart k 16 :=
  (topShiftChart P F t u).product (topFrequencyChart P t u)

theorem topRegularChart_bounded (P : Pencil k 6) (F : Poly k 8) (hom : F.IsHomogeneous 3) (t u : Vec k 2) :
    (topRegularChart P F t u).bounded 6 := by
  have sq (s : Vec k 2) : (polar F (topDirection P s)).totalDegree≤2 := (cubicPolar_homogeneous hom _).totalDegree_le
  have sb : (topShiftChart P F t u).bounded 2 := by simp [topShiftChart,Chart.bounded,sq]
  have fq (s : Vec k 2) : (rename (Fin.castAdd 2) (flagFrameQuadric (P.matrix s)⁻¹)).totalDegree≤4 :=
    (totalDegree_rename_le ..).trans ((flagFrameQuadric_homogeneous _).totalDegree_le.trans (by decide))
  have fl (s : Vec k 2) : (linForm (topDirection P s)).totalDegree≤4 :=
    (show (linForm (topDirection P s)).IsHomogeneous 1 from IsHomogeneous.sum _ _ _ fun i _ ↦
      isHomogeneous_C_mul_X _ _).totalDegree_le.trans (by decide)
  have fb : (topFrequencyChart P t u).bounded 4 := by simp [topFrequencyChart,Chart.bounded,fq,fl]
  exact Chart.bounded_meet (Chart.bounded_pullCoordinates sb _) (Chart.bounded_pullCoordinates fb _)

private theorem frequency_dimension [IsAlgClosed k] [NeZero (2:k)] (P : Pencil k 6) (rank : P.minRank 3)
    (t u : Vec k 2) (dt : (P.matrix t).det≠0) (du : (P.matrix u).det≠0) (ind : t 0*u 1-t 1*u 0≠0) :
    dimAtMost (topFrequencyChart P t u).carrier 4 := by
  let V := topFrequencyChart P t u
  obtain ⟨b,cb⟩ := V.exists_bound
  apply incidence_dimension_over_head (m:=6) (n:=2) V.carrier (Chart.complexity_carrier cb)
    {v | quad (P.matrix t)⁻¹ v=0 ∧ quad (P.matrix u)⁻¹ v=0}
    (a:=4) (d:=0) (regularPencil_topIntersections P rank t u dt du ind 0 0 (by simp) (by simp)).1
    (fun w m ↦ ((frequency_mem P t u w).mp m).1)
  intro v
  apply dimAtMost_zero_of_finite
  apply Set.Subsingleton.finite
  intro l hl r hr
  have fp (y : Vec k 2) : front (n:=2) (Fin.append v y)=v := funext (Fin.append_left v y)
  have bp (y : Vec k 2) : back (m:=6) (Fin.append v y)=y := funext (Fin.append_right v y)
  have pair (s : Vec k 2) (hl : dot (Fin.append v l) (topDirection P s)=0)
      (hr : dot (Fin.append v r) (topDirection P s)=0) : dot l s=dot r s := by
    have left := direction_pairing P s (Fin.append v l)
    have right := direction_pairing P s (Fin.append v r)
    rw [hl,fp,bp] at left
    rw [hr,fp,bp] at right
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination right-left
  have ls := ((frequency_mem P t u _).mp hl).2
  have rs := ((frequency_mem P t u _).mp hr).2
  have pt := pair t ls.1 rs.1
  have pu := pair u ls.2 rs.2
  funext i
  obtain ⟨c,e,eq⟩ := Pencil.parameterCoordinates t u ind (Pi.single i 1)
  change l ⬝ᵥ t=r ⬝ᵥ t at pt
  change l ⬝ᵥ u=r ⬝ᵥ u at pu
  rw [←dotProduct_single_one l i,←dotProduct_single_one r i,eq]
  simp only [dotProduct_add,dotProduct_smul,pt,pu]

theorem topRegularChart_codimension [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k 6)
    {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (rank : P.minRank 3) (t u : Vec k 2) (dt : (P.matrix t).det≠0) (du : (P.matrix u).det≠0)
    (ind : t 0*u 1-t 1*u 0≠0) : codimAtLeast (topRegularChart P F t u).carrier 6 := by
  apply Or.inr
  refine ⟨by decide,affineDim_le_of_dimAtMost (d:=10) (Chart.product_dimension (d:=6) (e:=4) _ _ ?_
    (frequency_dimension P rank t u dt du ind))⟩
  apply dimAtMost_subset _ (displacementPolars_dimension P hom model rank t u dt du ind
    (-(2:k)⁻¹ • ((P.matrix t)⁻¹ *ᵥ (fun j ↦ eval t (P.b j))))
    (-(2:k)⁻¹ • ((P.matrix u)⁻¹ *ᵥ (fun j ↦ eval u (P.b j)))))
  exact fun h m ↦ (shift_mem P F t u h).mp m

/-- Parameters at which the completed-square phase is constant on the
entire determinant open, after translating the frequency by the gradient. -/
def constantPhaseScales (P : Pencil k 6) (F : Poly k 8) (h w : Vec k 8) : Set k :=
  {r | ∃ c : k, ∀ s : Vec k 2,(P.matrix s).det≠0 →
    pencilPhase P (front (n:=2) (w+r • gradientAt F h)) (back (m:=6) (w+r • gradientAt F h)) s=c}

private theorem polynomial_zero_of_three_scales {S : Set k} (many : 2<S.encard) (p : Polynomial k)
    (low : p.natDegree≤2) (zeros : ∀ r∈S,p.IsRoot r) : p=0 := by
  classical
  by_contra nz
  have inside : S ⊆ (p.roots.toFinset : Set k) := fun r hr ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (zeros r hr))
  have cap := Set.encard_mono inside
  rw [Set.encard_coe_eq_coe_finsetCard] at cap
  have size := (Multiset.toFinset_card_le p.roots).trans (p.card_roots'.trans low)
  exact many.not_ge (cap.trans (by exact_mod_cast size))

/-- As soon as three geometric scales have constant phase, all six
equations of the fixed chart hold in the original shift and frequency. -/
theorem threeConstantScales_mem_topRegularChart [Infinite k] [NeZero (2:k)] (P : Pencil k 6)
    (F : Poly k 8) (t u : Vec k 2) (dt : (P.matrix t).det≠0) (du : (P.matrix u).det≠0)
    (h w : Vec k 8) (many : 2<(constantPhaseScales P F h w).encard) :
    Fin.append h w∈(topRegularChart P F t u).carrier := by
  let D := gradientAt F h
  let v := front (m:=6) (n:=2) w
  let e := front (m:=6) (n:=2) D
  have split (r : k) : front (n:=2) (w+r • D)=r • e+v := add_comm .. 
  have odd : ringChar k≠2 := by intro eq; have z : (ringChar k : k)=0 := ringChar.Nat.cast_ringChar; rw [eq,Nat.cast_ofNat] at z; exact NeZero.ne _ z
  have extract (s : Vec k 2) (reg : (P.matrix s).det≠0) :
      quad (P.matrix s)⁻¹ v=0 ∧ dot w (topDirection P s)=0 ∧ eval h (polar F (topDirection P s))=0 := by
    let A := (P.matrix s)⁻¹
    let z := topDirection P s
    have sym : A.IsSymm := ((P.sym₀.smul (s 0)).add (P.sym₁.smul (s 1))).inv
    have input (r : k) (hr : r∈constantPhaseScales P F h w) := Pencil.homogeneousParts k 6 P
      (front (n:=2) (w+r • D)) (back (m:=6) (w+r • D)) odd hr s reg
    let q := Polynomial.C (quad A e)*Polynomial.X^2 + Polynomial.C (2*dot e (A *ᵥ v))*Polynomial.X + Polynomial.C (quad A v)
    have Q : q=0 := by
      apply polynomial_zero_of_three_scales many q (by dsimp [q]; compute_degree)
      intro r hr
      have val := (input r hr).1
      rw [split,Pencil.quad_expand A sym] at val
      change q.eval r=0
      simp only [q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
      linear_combination val
    let l := Polynomial.C (dot D z)*Polynomial.X+Polynomial.C (dot w z)
    have L : l=0 := by
      apply polynomial_zero_of_three_scales many l (by dsimp [l]; compute_degree; decide)
      intro r hr
      have val := direction_pairing P s (w+r • D)
      rw [(input r hr).2,sub_self,mul_eq_zero,or_iff_right (NeZero.ne (2:k))] at val
      change (w+r • D) ⬝ᵥ z=0 at val
      change l.eval r=0
      simp only [l,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul] at val
      change (D ⬝ᵥ z)*r+w ⬝ᵥ z=0
      linear_combination val
    have vq := congrArg (Polynomial.eval 0) Q
    have wl := congrArg (Polynomial.eval 0) L
    have dl := congrArg (fun g : Polynomial k ↦ g.coeff 1) L
    refine ⟨by simpa [q,A] using vq,by simpa [l,z] using wl,?_⟩
    rw [eval_polar_eq_dot_gradient,show dot (topDirection P s) (gradientAt F h)=dot D z from dotProduct_comm ..]
    simpa [l,Polynomial.coeff_C_mul,Polynomial.coeff_C] using dl
  have first := extract t dt
  have second := extract u du
  apply (Chart.product_mem _ _ _).mpr
  rw [show Fin.append h w ∘ Fin.castAdd 8=h from funext (Fin.append_left h w),
    show Fin.append h w ∘ Fin.natAdd 8=w from funext (Fin.append_right h w)]
  exact ⟨(shift_mem P F t u h).mpr ⟨first.2.2,second.2.2⟩,
    (frequency_mem P t u w).mpr ⟨⟨first.1,second.1⟩,first.2.1,second.2.1⟩⟩

theorem constantPhaseScales_count [Infinite k] [NeZero (2:k)] (P : Pencil k 6) (F : Poly k 8)
    (t u : Vec k 2) (dt : (P.matrix t).det≠0) (du : (P.matrix u).det≠0) (h w : Vec k 8)
    (away : Fin.append h w∉(topRegularChart P F t u).carrier) : (constantPhaseScales P F h w).encard≤2 :=
  le_of_not_gt fun many ↦ away (threeConstantScales_mem_topRegularChart P F t u dt du h w many)

end DimensionGrowth.SixRegular
