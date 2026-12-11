/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalGeneralPlane
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints

/-! Polynomial factorizations of the two standard integral quadric
equations in the four target coordinates. Independence forces each
nonconstant factor to be a homogeneous linear form. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f : ℕ}

private theorem quadraticLinearFactors_homogeneous {a b : Poly k n} (da : a.totalDegree=1) (db : b.totalDegree=1)
    (hom : (a*b).IsHomogeneous 2) : a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 := by
  have linear (g : Poly k n) (deg : g.totalDegree=1) (zero : g.coeff 0=0) : g.IsHomogeneous 1 := by
    obtain ⟨v,_,e⟩ := affine_linear_of_degree_one g deg
    rw [e,zero,map_zero,zero_add]
    exact (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have paired (g h : Poly k n) (dg : g.totalDegree=1) (dh : h.totalDegree=1)
      (quad : (g*h).IsHomogeneous 2) (zero : g.coeff 0=0) : g.IsHomogeneous 1 ∧ h.IsHomogeneous 1 := by
    have lin := linear g dg zero
    have eq := component_mul_form lin h 1
    rw [show h*g=g*h from mul_comm ..,homogeneousComponent_of_mem quad] at eq
    have hc : C (h.coeff 0)*g=0 := by simpa [homogeneousComponent_zero] using eq.symm
    have ng : g≠0 := by rintro rfl; simp at dg
    exact ⟨lin,linear h dh (C_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right ng))⟩
  have atZero : eval (0 : Vec k n) (a*b)=0 := by rw [eval_zero]; exact hom.coeff_eq_zero (d:=0) (by simp)
  rw [map_mul,eval_zero] at atZero
  rcases mul_eq_zero.mp atZero with z | z
  · exact paired a b da db hom z
  · exact (paired b a db da ((mul_comm a b) ▸ hom) z).symm

private theorem outputFactors_notBothConstant {Q : Fin f → Poly k n} (ind : LinearIndependent k Q)
    {i j : Fin f} (ne : j≠i) {g a b : Poly k n} (eqi : Q i=g*a) (eqj : Q j=g*b)
    (da : a.totalDegree=0) (db : b.totalDegree=0) : False := by
  have ca := totalDegree_eq_zero_iff_eq_C.mp da
  have cb := totalDegree_eq_zero_iff_eq_C.mp db
  have na : a.coeff 0≠0 := fun z ↦ ind.ne_zero i (by rw [eqi,ca,z,map_zero,mul_zero])
  apply ind.notMem_span_image (s:={i}) (x:=j) (by simpa using ne)
  rw [Set.image_singleton]
  refine Submodule.mem_span_singleton.mpr ⟨b.coeff 0/a.coeff 0,?_⟩
  have constant (c : k) : C c*(g*a)=g*(C c*C (a.coeff 0)) :=
    (show C c*(g*a)=g*(C c*a) by ring).trans (congrArg (fun x ↦ g*(C c*x)) ca)
  calc
    _ = g*(C (b.coeff 0/a.coeff 0)*C (a.coeff 0)) := by rw [eqi,smul_eq_C_mul]; exact constant _
    _ = _ := by rw [←map_mul,div_mul_cancel₀ _ na,←cb,←eqj]

/-- The four independent quadratic coordinates of a map to a split
smooth quadric are products of two pairs of homogeneous linear forms. -/
theorem fourQuadrics_segreFactors (Q : Fin 4 → Poly k n) (hom : ∀ i,(Q i).IsHomogeneous 2)
    (ind : LinearIndependent k Q) (segre : Q 0*Q 3=Q 1*Q 2) :
    ∃ a b c d : Poly k n,a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧ c.IsHomogeneous 1 ∧ d.IsHomogeneous 1 ∧
      Q 0=a*c ∧ Q 1=a*d ∧ Q 2=b*c ∧ Q 3=b*d := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Poly k n)
  let a := gcd (Q 0) (Q 1)
  obtain ⟨c,d,q₀,q₁,unit⟩ := extract_gcd (Q 0) (Q 1)
  change Q 0=a*c at q₀
  change Q 1=a*d at q₁
  have ac : a*c≠0 := q₀ ▸ ind.ne_zero 0
  have ad : a*d≠0 := q₁ ▸ ind.ne_zero 1
  have na := left_ne_zero_of_mul ac
  have nc := right_ne_zero_of_mul ac
  have nd := right_ne_zero_of_mul ad
  have eq : c*Q 3=d*Q 2 := mul_left_cancel₀ na (by rw [←mul_assoc,←mul_assoc,←q₀,←q₁,segre])
  have cop : IsRelPrime c d := gcd_isUnit_iff_isRelPrime.mp unit
  obtain ⟨b,q₂'⟩ := cop.dvd_of_dvd_mul_left (show c∣d*Q 2 from ⟨Q 3,eq.symm⟩)
  have q₂ : Q 2=b*c := q₂'.trans (mul_comm ..)
  have q₃ : Q 3=b*d := mul_left_cancel₀ nc (by rw [eq,q₂']; ring)
  have bc : b*c≠0 := q₂ ▸ ind.ne_zero 2
  have nb := left_ne_zero_of_mul bc
  have hi₀ : a.totalDegree+c.totalDegree=2 := by rw [←totalDegree_mul_of_isDomain na nc,←q₀]; exact (hom 0).totalDegree (ind.ne_zero 0)
  have hi₁ : a.totalDegree+d.totalDegree=2 := by rw [←totalDegree_mul_of_isDomain na nd,←q₁]; exact (hom 1).totalDegree (ind.ne_zero 1)
  have hi₂ : b.totalDegree+c.totalDegree=2 := by rw [←totalDegree_mul_of_isDomain nb nc,←q₂]; exact (hom 2).totalDegree (ind.ne_zero 2)
  have pc : c.totalDegree≠0 := fun z ↦ outputFactors_notBothConstant ind (i:=0) (j:=1) (by decide) q₀ q₁ z (by omega)
  have pa : a.totalDegree≠0 := fun z ↦ outputFactors_notBothConstant ind (i:=0) (j:=2) (by decide)
    (q₀.trans (mul_comm ..)) q₂' z (by omega)
  have h₀ : (a*c).IsHomogeneous 2 := q₀ ▸ hom 0
  have h₁ : (a*d).IsHomogeneous 2 := q₁ ▸ hom 1
  have h₂ : (b*c).IsHomogeneous 2 := q₂ ▸ hom 2
  obtain ⟨ha,hc⟩ := quadraticLinearFactors_homogeneous (by omega) (by omega) h₀
  have hb := (quadraticLinearFactors_homogeneous (by omega) (by omega) h₂).1
  have hd := (quadraticLinearFactors_homogeneous (by omega) (by omega) h₁).2
  exact ⟨a,b,c,d,ha,hb,hc,hd,q₀,q₁,q₂,q₃⟩

/-- Three independent quadratic coordinates on a split quadric cone
are a common nonzero scalar times the binary Veronese system. -/
theorem threeQuadrics_coneFactors (Q : Fin 3 → Poly k n) (hom : ∀ i,(Q i).IsHomogeneous 2)
    (ind : LinearIndependent k Q) (cone : Q 0*Q 2=Q 1^2) :
    ∃ (r : k) (a b : Poly k n),r≠0 ∧ a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧
      Q 0=C r*a^2 ∧ Q 1=C r*a*b ∧ Q 2=C r*b^2 := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Poly k n)
  let g := gcd (Q 0) (Q 1)
  obtain ⟨a,b,q₀,q₁,unit⟩ := extract_gcd (Q 0) (Q 1)
  change Q 0=g*a at q₀
  change Q 1=g*b at q₁
  have ga : g*a≠0 := q₀ ▸ ind.ne_zero 0
  have gb : g*b≠0 := q₁ ▸ ind.ne_zero 1
  have ng := left_ne_zero_of_mul ga
  have na := right_ne_zero_of_mul ga
  have nb := right_ne_zero_of_mul gb
  have eq : a*Q 2=b^2*g := mul_left_cancel₀ ng (by rw [←mul_assoc,←q₀,cone,q₁]; ring)
  have cop : IsRelPrime a b := gcd_isUnit_iff_isRelPrime.mp unit
  have copSq : IsRelPrime a (b^2) := cop.pow_right
  obtain ⟨e,ge⟩ := copSq.dvd_of_dvd_mul_left (show a∣b^2*g from ⟨Q 2,eq.symm⟩)
  have eQ₀ : Q 0=e*a^2 := by rw [q₀,ge]; ring
  have eQ₁ : Q 1=e*a*b := by rw [q₁,ge]; ring
  have eQ₂ : Q 2=e*b^2 := mul_left_cancel₀ na (by rw [eq,ge]; ring)
  have ne : e≠0 := right_ne_zero_of_mul (ge ▸ ng)
  have aDeg : g.totalDegree+a.totalDegree=2 := by rw [←totalDegree_mul_of_isDomain ng na,←q₀]; exact (hom 0).totalDegree (ind.ne_zero 0)
  have bDeg : g.totalDegree+b.totalDegree=2 := by rw [←totalDegree_mul_of_isDomain ng nb,←q₁]; exact (hom 1).totalDegree (ind.ne_zero 1)
  have gDeg : g.totalDegree=a.totalDegree+e.totalDegree := ge ▸ totalDegree_mul_of_isDomain na ne
  have pos : a.totalDegree≠0 := fun z ↦ outputFactors_notBothConstant ind (i:=0) (j:=1) (by decide) q₀ q₁ z (by omega)
  have ec := totalDegree_eq_zero_iff_eq_C.mp (show e.totalDegree=0 by omega)
  have h₀ : (g*a).IsHomogeneous 2 := q₀ ▸ hom 0
  have h₁ : (g*b).IsHomogeneous 2 := q₁ ▸ hom 1
  have ha := (quadraticLinearFactors_homogeneous (by omega) (by omega) h₀).2
  have hb := (quadraticLinearFactors_homogeneous (by omega) (by omega) h₁).2
  exact ⟨e.coeff 0,a,b,fun z ↦ ne (by rw [ec,z,map_zero]),ha,hb,by rwa [←ec],by rwa [←ec],by rwa [←ec]⟩

private theorem linearProduct_vertex {a b : Poly k n} (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1)
    (p : Vec k n) (za : eval p a=0) (zb : eval p b=0) : p∈vertex (a*b) := by
  have product : polar (a*b) p=polar a p*b+a*polar b p := by
    simp only [polar,pderiv_mul,smul_eq_C_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  change polar (a*b) p=0
  rw [product,polar_homogeneous_one ha,polar_homogeneous_one hb,za,zb,map_zero,zero_mul,mul_zero,zero_add]

/-- With no common vertex, the four linear Segre factors are actual
coordinates on the entire normal source. -/
theorem quaternaryNormal_segreCoordinates (M : NormalForms k 4 4)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (segre : M.outputs 0*M.outputs 3=M.outputs 1*M.outputs 2) :
    ∃ V : Matrix (Fin 4) (Fin 4) k,V.det≠0 ∧
      M.outputs 0=linForm (V 0)*linForm (V 2) ∧ M.outputs 1=linForm (V 0)*linForm (V 3) ∧
      M.outputs 2=linForm (V 1)*linForm (V 2) ∧ M.outputs 3=linForm (V 1)*linForm (V 3) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,q₀,q₁,q₂,q₃⟩ := fourQuadrics_segreFactors M.outputs M.quadratic M.independent segre
  obtain ⟨u,rfl⟩ := homogeneous_one ha
  obtain ⟨v,rfl⟩ := homogeneous_one hb
  obtain ⟨w,rfl⟩ := homogeneous_one hc
  obtain ⟨z,rfl⟩ := homogeneous_one hd
  let V : Matrix (Fin 4) (Fin 4) k := ![u,v,w,z]
  have inject : Function.Injective V.mulVecLin := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro p hp
    have value (i : Fin 4) : eval p (linForm (V i))=0 := by
      have row := congrFun hp i
      change ∑ j,V i j*p j=0 at row
      simpa [linForm] using row
    apply essential
    intro i
    fin_cases i
    · change p∈vertex (M.outputs 0); rw [q₀]; exact linearProduct_vertex ha hc p (value 0) (value 2)
    · change p∈vertex (M.outputs 1); rw [q₁]; exact linearProduct_vertex ha hd p (value 0) (value 3)
    · change p∈vertex (M.outputs 2); rw [q₂]; exact linearProduct_vertex hb hc p (value 1) (value 2)
    · change p∈vertex (M.outputs 3); rw [q₃]; exact linearProduct_vertex hb hd p (value 1) (value 3)))
  exact ⟨V,((Matrix.mulVec_injective_iff_isUnit.mp inject).map Matrix.detMonoidHom).ne_zero,q₀,q₁,q₂,q₃⟩

end DimensionGrowth
