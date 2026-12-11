/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetAverageBound
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionEffective
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantTraceDual
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Extending an original eight-dimensional determinant section to a
nine-dimensional matrix presentation over its own residue field. In
the Hermitian case Frobenius transposes the matrix of linear forms,
so every coefficient of its determinant belongs to the base field. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E]

private theorem rationalTrace {A B : Mat E 3} (degree : finrank k E=1 ∨ finrank k E=2)
    (a : finrank k E=2 → frobeniusAdj (k:=k) A=A) (b : finrank k E=2 → frobeniusAdj (k:=k) B=B) :
    (A*B).trace∈Set.range (algebraMap k E) := by
  rcases degree with one|two
  · exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one).surjective _
  · exact hermitianProduct_trace_in_base A B (a two) (b two)

/-- The full determinant in any rational coordinate frame descends
coefficient by coefficient through the split or Hermitian presentation. -/
theorem determinantFrame_polynomial {n : ℕ} (V : Vec k n →ₗ[k] Mat E 3)
    (degree : finrank k E=1 ∨ finrank k E=2) (fixed : ∀ x, finrank k E=2 → frobeniusAdj (k:=k) (V x)=V x) :
    ∃ G : Poly k n, G.IsHomogeneous 3 ∧ ∀ y, algebraMap k E (eval y G)=(V y).det := by
  classical
  let e (i : Fin n) : Vec k n := Pi.single i 1
  let M : Mat (Poly E n) 3 := Matrix.of fun i j ↦ ∑ u, C ((V (e u)) i j)*X u
  let ι := algebraMap k E
  let P := M.det
  have member : P∈Set.range (MvPolynomial.map ι) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    obtain ⟨d,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    rcases degree with one|two
    · exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one).surjective _
    let φ := (FiniteField.frobeniusAlgHom k E).toRingHom
    have trans : M.map (MvPolynomial.map φ)=Mᵀ := by
      apply Matrix.ext
      intro i j
      change MvPolynomial.map φ (∑ u, C ((V (e u)) i j)*X u)=∑ u, C ((V (e u)) j i)*X u
      simp only [map_sum,map_mul,map_C,map_X]
      exact Finset.sum_congr rfl fun u _ ↦ congrArg (fun a : E ↦ C a*X u) (congrFun (congrFun (fixed (e u) two) j) i)
    have pfix : MvPolynomial.map φ P=P := by
      change MvPolynomial.map φ M.det=M.det
      rw [RingHom.map_det,RingHom.mapMatrix_apply,trans,det_transpose]
    apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp
    change φ (P.coeff d)=P.coeff d
    simpa only [coeff_map] using congrArg (fun f : Poly E n ↦ f.coeff d) pfix
  obtain ⟨G,recover⟩ := member
  have linear (i j : Fin 3) : (M i j).IsHomogeneous 1 := by
    change (∑ u, C ((V (e u)) i j)*X u).IsHomogeneous 1
    exact IsHomogeneous.sum _ _ 1 fun u _ ↦ isHomogeneous_C_mul_X _ u
  have cubic : P.IsHomogeneous 3 := detHom M linear
  have hom : G.IsHomogeneous 3 := by
    intro d hd
    apply cubic
    rw [←recover,coeff_map]
    exact (map_ne_zero_iff _ ι.injective).mpr hd
  refine ⟨G,hom,fun y ↦ ?_⟩
  have basis : ∑ u, y u • e u=y := by
    funext i
    simp [e,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  have coords : M.map (eval (ι ∘ y))=V y := by
    ext i j : 2
    change eval (ι ∘ y) (∑ u, C ((V (e u)) i j)*X u)=_
    simp only [map_sum,map_mul,eval_C,eval_X,Function.comp_apply]
    have expansion : ∑ u, y u • V (e u)=V y := by simpa only [map_sum,map_smul] using congrArg V basis
    have entries := congrArg (fun T : Mat E 3 ↦ T i j) expansion
    change (∑ u, y u • V (e u)) i j=V y i j at entries
    rw [Matrix.sum_apply] at entries
    change ∑ u, y u • (V (e u) i j)=V y i j at entries
    simpa only [Algebra.smul_def,ι,mul_comm] using entries
  rw [map_eval,show map (algebraMap k E) G=P from recover]
  exact ((eval (ι ∘ y)).map_det M).trans (congrArg Matrix.det coords)

/-- An eight-dimensional matrix presentation with nonzero rational
trace normal furnishes the full nine-dimensional cubic presentation
required by `Claim.matrixCorrelation`, over exactly the same field extension. -/
theorem determinantSection_fullPresentation [NeZero (2:E)] (F : Poly k 8) (U : Vec k 8 →ₗ[k] Mat E 3)
    (N : Mat E 3) (sectionModel : matrixPresentation F U N) (nz : N≠0)
    (degree : finrank k E=1 ∨ finrank k E=2) :
    ∃ (G : Poly k 9) (V : Vec k 9 →ₗ[k] Mat E 3), G.IsHomogeneous 3 ∧ matrixPresentation G V 0 := by
  classical
  let rational (M : Mat E 3) := finrank k E=2 → frobeniusAdj (k:=k) M=M
  have old (x : Vec k 8) : rational (U x) ∧ (N*U x).trace=0 := by
    have mem : U x∈Set.range U := ⟨x,rfl⟩
    rw [sectionModel.2.1] at mem
    exact mem
  have transversal : ∃ B : Mat E 3, rational B ∧ (N*B).trace≠0 := by
    by_contra! none
    apply nz
    rcases degree with one|two
    · apply Matrix.ext_iff_trace_mul_right.mpr
      intro M
      simpa using none M (fun h ↦ (show False by omega).elim)
    · exact hermitianTrace_nondegenerate (k:=k) N (sectionModel.2.2.1 two) (fun M fixed ↦ none M (fun _ ↦ fixed))
  obtain ⟨Y,yr,yt⟩ := transversal
  obtain ⟨c,hc⟩ := rationalTrace degree sectionModel.2.2.1 yr
  have nc : c≠0 := fun z ↦ yt (hc.symm.trans (by rw [z,map_zero]))
  let B := c⁻¹ • Y
  have br : rational B := fun two ↦ (rationalAdj_smul c⁻¹ Y).trans (congrArg (c⁻¹ • ·) (yr two))
  have bt : (N*B).trace=1 := by
    rw [show N*B=c⁻¹ • (N*Y) from mul_smul_comm c⁻¹ N Y,trace_smul,Algebra.smul_def,←hc,←map_mul,inv_mul_cancel₀ nc,map_one]
  let V : Vec k 9 →ₗ[k] Mat E 3 := {
    toFun := fun y ↦ U (Fin.init y)+y (Fin.last 8) • B
    map_add' := by intro y z; change U (Fin.init y+Fin.init z)+(y _+z _) • B=_; rw [map_add,add_smul]; abel
    map_smul' := by intro t y; change U (t • Fin.init y)+(t*y _) • B=_; rw [map_smul,mul_smul,smul_add]; rfl }
  have vt (y : Vec k 9) : (N*V y).trace=algebraMap k E (y (Fin.last 8)) := by
    change (N*(U (Fin.init y)+y (Fin.last 8) • B)).trace=_
    rw [mul_add,trace_add,(old _).2,zero_add,mul_smul_comm,trace_smul,bt,Algebra.smul_def,mul_one]
  have vr (y : Vec k 9) : rational (V y) := by
    intro two
    change frobeniusAdj (k:=k) (U (Fin.init y)+y _ • B)=_
    rw [rationalAdj_add,rationalAdj_smul,(old _).1 two,br two]
    rfl
  have inj : Function.Injective V := by
    intro x y eq
    have last : x (Fin.last 8)=y (Fin.last 8) := (algebraMap k E).injective
      ((vt x).symm.trans ((congrArg (fun M : Mat E 3 ↦ (N*M).trace) eq).trans (vt y)))
    change U (Fin.init x)+x (Fin.last 8) • B=U (Fin.init y)+y (Fin.last 8) • B at eq
    rw [last,add_left_inj] at eq
    have init := sectionModel.1 eq
    exact funext (Fin.lastCases last (fun i ↦ congrFun init i))
  have image : Set.range V={M | rational M ∧ ((0 : Mat E 3)*M).trace=0} := by
    ext M
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨vr y,by simp⟩
    · rintro ⟨mr,_⟩
      obtain ⟨d,hd⟩ := rationalTrace degree sectionModel.2.2.1 mr
      have mem : M-d • B∈Set.range U := by
        rw [sectionModel.2.1]
        refine ⟨fun two ↦ ?_,?_⟩
        · rw [rationalAdj_sub,rationalAdj_smul,mr two,br two]
        · rw [mul_sub,trace_sub,mul_smul_comm,trace_smul,bt,Algebra.smul_def,mul_one,hd,sub_self]
      obtain ⟨x,hx⟩ := mem
      refine ⟨Fin.snoc x d,?_⟩
      change U (Fin.init (Fin.snoc x d : Vec k 9))+(Fin.snoc x d : Vec k 9) (Fin.last 8) • B=M
      rw [Fin.init_snoc,Fin.snoc_last,hx,sub_add_cancel]
  obtain ⟨G,hom,val⟩ := determinantFrame_polynomial V degree vr
  refine ⟨G,V,hom,inj,image,fun _ ↦ ?_,1,one_ne_zero,fun x ↦ (val x).trans (one_mul _).symm⟩
  ext i j
  exact zero_pow (ne_of_gt Fintype.card_pos)

/-- Starting from a geometrically specified effective section, the
direct inputs `Claim.formsOfDeterminant` and `Claim.matrixCorrelation` leave the rational point counts
of the four exceptional sets along the actual frequency line. -/
theorem determinantCoset_geometricLineBound (descent : Claim.formsOfDeterminant)
    (estimate : Claim.matrixCorrelation) :
    ∃ (C : ℝ) (p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ F : Poly k 8, F.IsHomogeneous 3 →
      (determinantSection (geometric F) 2 ∨ determinantSection (geometric F) 3) →
      ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra k E),
        (finrank k E=1 ∨ finrank k E=2) ∧
        ∃ (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3), (N.rank=2 ∨ N.rank=3) ∧ matrixPresentation F U N ∧
          ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l : Vec k 8, ∃ A : Mat E 3,
            (finrank k E=2 → frobeniusAdj (k:=k) A=A) ∧ (∀ x, algebraMap k E (dot l x)=(A*U x).trace) ∧
            ∀ h : Vec k 8, h≠0 → ‖correlationFT ψ (centered F Set.univ) h l‖ ≤
              C*(residueSize k^3+(∑ i ∈ Finset.Icc 4 7,
                ((Finset.univ.filter (fun t : k ↦ detExceptional i (U h) (A+t • N))).card : ℝ)*
                 residueSize k^i)/residueSize k) := by
  obtain ⟨p,desc⟩ := descent
  obtain ⟨C,q,bound⟩ := determinantCoset_exceptionalLineBound estimate
  refine ⟨C,max 2 (max p q),?_⟩
  intro k _ _ large F hom that
  obtain ⟨r,rank,model⟩ : ∃ r, (r=2 ∨ r=3) ∧ determinantSection (geometric F) r := by
    rcases that with model|model
    · exact ⟨2,Or.inl rfl,model⟩
    · exact ⟨3,Or.inr rfl,model⟩
  have both := (le_max_right 2 (max p q)).trans_lt large
  have effective := geometricDeterminantSection_effective F (show r≠0 by omega) model
  obtain ⟨E,field,finite,algebra,degree,U,N,hr,pres⟩ :=
    desc k ((le_max_left p q).trans_lt both) 8 r F effective hom (Or.inr ⟨rank,model⟩)
  let : Field E := field
  let : Fintype E := finite
  let : Algebra k E := algebra
  have expected : N.rank=2 ∨ N.rank=3 := rank.imp hr.trans hr.trans
  have nz : N≠0 := by rintro rfl; rw [rank_zero] at expected; omega
  have high : 2<ringChar E := ((le_max_left 2 (max p q)).trans_lt large).trans_eq (Algebra.ringChar_eq k E)
  let : NeZero (2:E) := ⟨fun z ↦ high.not_ge (Nat.le_of_dvd (by decide : 0<2)
    ((ringChar.spec E 2).mp (by simpa using z)))⟩
  obtain ⟨G,V,_,full⟩ := determinantSection_fullPresentation F U N pres nz degree
  exact ⟨E,field,finite,algebra,degree,U,N,expected,pres,
    bound k E ((le_max_right p q).trans_lt both) degree F G U V N pres full⟩

end DimensionGrowth
