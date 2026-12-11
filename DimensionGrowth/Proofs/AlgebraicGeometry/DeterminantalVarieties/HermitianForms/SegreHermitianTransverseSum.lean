/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianTransverseChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianTransverseChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianNormShell
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-! The actual Hermitian two-endpoint trace for an invertible output,
with arbitrary ground-field linear functionals on the original
coefficients and points. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def segreHermitianPairSum (ψ : AddChar k ℂ) (p : Vec E 2) (W : Vec E 4)
    (d : Dual k (Vec E 4)) (w : Dual k (Vec E 2)) : ℂ :=
  ∑ v : k × k × Vec E 2,if segreHermitianPairOpen p W v then
    ψ (v.2.1*d (segreHermitianValue k (v.2.2+p))+w v.2.2) else 0

def segreHermitianCross (k : Type) [Field k] [Fintype k] {E : Type} [Field E] [Algebra k E]
    (p X : Vec E 2) : E →ₗ[k] Vec E 4 where
  toFun u := u • binarySegre X (hermitianConj k E ∘ p)+hermitianConj k E u • binarySegre p
    (hermitianConj k E ∘ X)
  map_add' a b := by rw [map_add,add_smul,add_smul];abel
  map_smul' b u := by
    change (b • u) • _+hermitianConj k E (b • u) • _=b • _
    rw [show hermitianConj k E (b • u)=b • hermitianConj k E u from
      (FiniteField.frobeniusAlgHom k E).toLinearMap.map_smul b u,
      smul_add,smul_assoc,smul_assoc]

def segreHermitianPointLine (k : Type) [Field k] {E : Type} [Field E] [Algebra k E] (X : Vec E 2) :
    E →ₗ[k] Vec E 2 := ((LinearMap.id (R:=E) (M:=E)).smulRight X).restrictScalars k

def segreHermitianTraceFrequency (a : k) (p X : Vec E 2) (d : Dual k (Vec E 4))
  (w : Dual k (Vec E 2)) : Dual k E × k :=
  (a • (d.comp (segreHermitianCross k p X))+w.comp (segreHermitianPointLine k X),
    d (segreHermitianValue k X)-a*d (segreHermitianValue k p)-w p)

omit [Fintype E] in
private theorem expandHermitian (p X : Vec E 2) (u : E) (s : k) :
    segreHermitianValue k (u • X+(algebraMap k E s) • p)=
      (u*hermitianConj k E u) • segreHermitianValue k X+(algebraMap k E s)
        • segreHermitianCross k p X u+
      (algebraMap k E s)^2 • segreHermitianValue k p := by
  have con : conjugateBlock k (u • X+(algebraMap k E s) • p)=hermitianConj k E u •
    conjugateBlock k X+
      (algebraMap k E s) • conjugateBlock k p := by
    funext i
    change hermitianConj k E (u*X i+algebraMap k E s*p i)=_
    rw [map_add, map_mul, map_mul, show hermitianConj k E (algebraMap k E s)=_ from
      (FiniteField.frobeniusAlgHom k E).commutes s];rfl
  have expansion (u t s : E) (X V P Y : Vec E 2) :
      binarySegre (u • X+s • P) (t • V+s • Y)=(u*t) • binarySegre X V+
        s • (u • binarySegre X Y+t • binarySegre P V)+s^2 • binarySegre P Y := by
    funext i;fin_cases i <;> simp [binarySegre] <;> ring
  change binarySegre _ (conjugateBlock k _) = _
  rw [con]
  exact expansion _ _ _ _ _ _ _

private theorem hermitianPhase_value (deg : finrank k E=2) (p X : Vec E 2) (a : k)
    (d : Dual k (Vec E 4)) (w : Dual k (Vec E 2)) (u : E) (t : k)
      (hit : segreHermitianNormOpen a (u, t)) :
    let v := segreHermitianTransversePoint p X a (u,t)
    let c := segreHermitianTraceFrequency a p X d w
    v.2.1*d (segreHermitianValue k (v.2.2+p))+w v.2.2=a*d (segreHermitianValue k p)+(c.1 u+c.2*t) :=
      by
  obtain ⟨shell,_,t1⟩ := hit
  have n1 := sub_ne_zero.mpr t1.symm
  let ι := algebraMap k E
  have plus : u • X-ι t • p+p=u • X+ι (1-t) • p := by rw [map_sub,map_one,sub_smul,one_smul];abel
  have norm : u*hermitianConj k E u=ι (Algebra.norm k u) :=
    (mul_comm ..).trans (hermitianConj_norm deg u).symm
  have tower (s : k) (y : Vec E 4) : ι s • y=s • y := IsScalarTower.algebraMap_smul E s y
  change a/(1-t)*d (segreHermitianValue k (u • X-ι t • p+p))+w (u • X-ι t • p)=_
  rw [plus, expandHermitian, norm, ←map_pow, tower, tower, tower, map_add, map_add, map_smul,
    map_smul, map_smul,
    map_sub,IsScalarTower.algebraMap_smul E t p,w.map_smul t p]
  change a/(1-t)*(Algebra.norm k u*d (segreHermitianValue k X)+(1-t)*d
    (segreHermitianCross k p X u)+(1-t)^2*d (segreHermitianValue k p))+
    (w (u • X)-t*w p)=a*d (segreHermitianValue k p)+((a*d (segreHermitianCross k p X u)+w (u • X))+
    (d (segreHermitianValue k X)-a*d (segreHermitianValue k p)-w p)*t)
  field_simp [n1]
  dsimp only at shell
  linear_combination (d (segreHermitianValue k X))*shell

theorem segreHermitian_traceRepresent (deg : finrank k E=2) (L : Dual k E) :
    ∃ c : E,segreNormLinear c=L := by
  let T := Algebra.traceForm k E
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr (fun x hz ↦
    (traceForm_nondegenerate k E).1 x (fun z ↦ DFunLike.congr_fun hz z))
  obtain ⟨z, eq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp : finrank k E=finrank k (Dual k E))).mp inj L
  exact ⟨hermitianConj k E z, by change T (hermitianConj k E (hermitianConj k E z))=L;rw
    [hermitianConj_involutive deg z, eq]⟩

private theorem shellTrivial (deg : finrank k E=2) (a : k) (c : E) (D : k) (ψ : AddChar k ℂ) :
    ‖segreNormSurface a c D ψ true‖≤2*(residueSize k)^2 := by
  let q := residueSize k
  unfold segreNormSurface
  rw [Finset.sum_comm]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : E,(2:ℝ) := Finset.sum_le_sum fun u _ ↦ by
      let P : Polynomial k := Polynomial.X^2-Polynomial.X+Polynomial.C (a*Algebra.norm k u)
      have nz : P≠0 := fun zero ↦
          (one_ne_zero : (1:k)≠0) (by simpa [P, Polynomial.coeff_X_pow,
          Polynomial.coeff_X] using congrArg (fun f : Polynomial k ↦ f.coeff 2) zero)
      let Z := Finset.univ.filter (fun t : k ↦ a*Algebra.norm k u=t*(1-t))
      have card : Z.card≤2 := by
        apply (Polynomial.card_le_degree_of_subset_roots (p:=P) (Z:=Z) (fun t ht ↦
          (Polynomial.mem_roots nz).mpr ?_)).trans
        · dsimp [P];compute_degree
        · change Polynomial.eval t P=0
          simp [P];linear_combination (Finset.mem_filter.mp ht).2
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ t : k,if t∈Z then (1:ℝ) else 0 := Finset.sum_le_sum fun t _ ↦ by
          by_cases h : a*Algebra.norm k u=t*(1-t) <;> simp [Z, h] <;> split_ifs <;> simp
            [AddChar.norm_apply]
        _ = (Z.card:ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast card
    _ = _ := by simp [Module.card_eq_pow_finrank (K:=k) (V:=E),deg,residueSize];ring

/-- The actual Hermitian trace on every transverse presentation. A q² term
requires the two trace coefficients and the ratio coefficient to vanish. The open norm-quadric
transform gives O(q) at all other twists. -/
theorem segreHermitian_transverseTrace (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
  (odd : ringChar k≠2)
    (p X : Vec E 2) (a : k) (na : a≠0) (ind : segreRulingDet X p≠0) (d : Dual k (Vec E 4))
      (w : Dual k (Vec E 2)) :
    let S := segreHermitianPairSum ψ p
      (algebraMap k E a • segreHermitianValue k p+segreHermitianValue k X) d w
    ‖S‖≤2*(residueSize k)^2 ∧ (segreHermitianTraceFrequency a p X d w≠0 → ‖S‖≤2*residueSize k+2) :=
      by
  let C := segreHermitianTraceFrequency a p X d w
  obtain ⟨c,cc⟩ := segreHermitian_traceRepresent deg C.1
  let W := algebraMap k E a • segreHermitianValue k p+segreHermitianValue k X
  let A := a*d (segreHermitianValue k p)
  let S := segreHermitianPairSum ψ p W d w
  let B := segreNormSurface a c C.2 ψ true
  have eq : ψ A*B=S := by
    let g (z : E × k) := A+(C.1 z.1+C.2*z.2)
    have square : ψ A*B=∑ z : E × k,if segreHermitianNormOpen a z then ψ (g z) else 0 := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      dsimp only [B,segreNormSurface]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        by_cases ht : t=0 <;> by_cases one : t=1 <;> by_cases shell : a*Algebra.norm k u=t*(1-t) <;>
          simp [segreHermitianNormOpen,g,cc,ht,one,shell,AddChar.map_add_eq_mul]
    rw [square]
    dsimp only [S,segreHermitianPairSum]
    rw [←Finset.sum_filter,←Finset.sum_filter]
    have bij := segreHermitian_transverseFibre deg p X a na ind
    apply Finset.sum_bij (fun z _ ↦ segreHermitianTransversePoint p X a z)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,bij.1 (Finset.mem_filter.mp hz).2⟩)
      (fun _ h _ j e ↦ bij.2.1 (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp j).2 e)
    · intro y hy
      obtain ⟨z,on,value⟩ := bij.2.2 (Finset.mem_filter.mp hy).2
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩,value⟩
    · rintro ⟨u,t⟩ h
      exact congrArg ψ (hermitianPhase_value deg p X a d w u t (Finset.mem_filter.mp h).2).symm
  change ‖S‖≤_ ∧ (_ → ‖S‖≤_)
  rw [←eq,norm_mul,AddChar.norm_apply,one_mul]
  refine ⟨shellTrivial deg a c C.2 ψ, fun nonzero ↦ segreHermitian_normSurface_cut deg ψ nt odd
    a na c C.2 ?_⟩
  by_contra! both
  apply nonzero
  apply Prod.ext
  · change C.1=0
    rw [←cc,both.1];exact LinearMap.ext fun z ↦ by simp [segreNormLinear]
  · exact both.2

end DimensionGrowth
