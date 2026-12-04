import Mathlib

namespace FiveCycleImages

abbrev Obs8 := Fin 8 → ℝ
abbrev Obs9 := Fin 9 → ℝ

structure Params where
  b : ℝ
  t : ℝ
  y : ℝ
  x : ℝ
  z : ℝ

def common (b t y : ℝ) : Prop :=
  0 < b ∧ b < 1 ∧ 0 < t ∧ t < 1 ∧ 0 < y ∧ y < 1 - t

def unit (x : ℝ) : Prop := 0 < x ∧ x < 1

def domain04 (p : Params) : Prop := common p.b p.t p.y ∧ unit p.x ∧ unit p.z

def output04 (hybridArc : Bool) (p : Params) : Obs9 :=
  let b := p.b
  let x := p.x
  let t := p.t
  let y := p.y
  let n := if hybridArc then (3*t*p.z*x^3*b - 2*y*x^6*b^3)/5 else b*t*x^3
  let k := if hybridArc then b*t*x^3 - 2*n/3 + y*b^3*x^6/3
    else p.z*x^3*b*(t+x^3*b^2*y)
  ![n+y, b, t-n, n+b*y, b*t-n, t*x-n, b*t*x-n, n+b^3*y, k]

def member04 (hybridArc : Bool) (o : Obs9) : Prop :=
  let b := o 1
  let y := (o 3 - o 0) / (b-1)
  let n := o 0 - y
  let t := o 2 + n
  let r := o 5 + n
  let x := r / t
  common b t y ∧ 0 < r ∧ r < t ∧
    o 4 = b*t-n ∧ o 6 = b*r-n ∧ o 7 = n+b^3*y ∧
    (if hybridArc then
       unit ((5*n+2*y*x^6*b^3)/(3*t*x^3*b)) ∧ o 8 = b*t*x^3-2*n/3+y*b^3*x^6/3
     else
       n = b*t*x^3 ∧ unit (o 8 / (x^3*b*(t+x^3*b^2*y))))

-- Effective z is t*x₁*x₂. The observation test recovers x₂².
def domain5 (p : Params) : Prop :=
  common p.b p.t p.y ∧ unit p.x ∧ 0 < p.z ∧ p.z^2 < p.t^2*p.x^2

def output5 (p : Params) : Obs9 :=
  let a := p.y*p.b^3*p.x^6
  ![p.y-a, p.b, p.t+a, p.b*p.y-a, p.b*p.t+a, p.z+a, p.b^3*p.y-a,
    p.b*p.z+a, p.b*p.x^2*p.z+a]

def member5 (o : Obs9) : Prop :=
  let b := o 1
  let p := (o 3 - b*o 0)/(b-1)
  let y := o 0+p
  let t := o 2-p
  let v := o 5-p
  let w := o 8-p
  let Q := w/(b*v)
  common b t y ∧ 0 < v ∧ unit Q ∧ v^2 < t^2*Q ∧
    p = y*b^3*Q^3 ∧ o 4 = b*t+p ∧ o 6 = b^3*y-p ∧ o 7 = b*v+p

-- Effective x is t*x₂ and z is x₁⁶.
def domain1 (p : Params) : Prop :=
  common p.b p.t p.y ∧ 0 < p.x ∧ p.x < p.t ∧ unit p.z

def output1 (p : Params) : Obs8 :=
  let g := p.b*p.x+p.y*p.b^3
  ![p.y*(1-p.b^3), p.b, p.t+p.y*p.b^3, p.b*p.y*(1-p.b^2),
    p.b*p.t+p.y*p.b^3, p.x+p.y*p.b^3, g, p.z*g]

def member1 (o : Obs8) : Prop :=
  let b := o 1
  let y := o 0/(1-b^3)
  let t := o 2-y*b^3
  let w := o 5-y*b^3
  common b t y ∧ 0 < w ∧ w < t ∧ 0 < o 7 ∧ o 7 < o 6 ∧
    o 3 = b*y*(1-b^2) ∧ o 4 = b*t+y*b^3 ∧ o 6 = b*w+y*b^3

-- Effective z is t*x₃. Effective b is x₁*x₂, so 0 < x₂ < 1 iff b < x₁.
def domain6 (p : Params) : Prop :=
  common p.b p.t p.y ∧ unit p.x ∧ p.b^2 < p.x^2 ∧ 0 < p.z ∧ p.z < p.t

def output6 (p : Params) : Obs8 :=
  let n := p.b*p.z*p.x^2
  ![n+p.y, p.b, p.t-n, p.z-n, n+p.b*p.y,
    p.b*p.t-n, p.b*p.z-n, n+p.b^3*p.y/p.x^2]

def member6 (o : Obs8) : Prop :=
  let b := o 1
  let y := (o 4-o 0)/(b-1)
  let n := o 0-y
  let t := o 2+n
  let r := o 3+n
  let Q := n/(b*r)
  common b t y ∧ 0 < r ∧ r < t ∧ b^2 < Q ∧ Q < 1 ∧
    o 5 = b*t-n ∧ o 6 = b*r-n ∧ o 7 = n+b^3*y/Q

end FiveCycleImages
