#let sea = rgb("#082c40")
#let ink = rgb("#152b37")
#let copper = rgb("#98321b")
#let gold = rgb("#f5bd52")
#let sand = rgb("#f6f1e9")
#let sans = "Avenir Next"
#let mono = ("Menlo", "STIX Two Math")
#let rule() = line(length: 100%, stroke: .6pt + rgb("#cbbda5"))
#let label(s) = text(font: sans, size: 8pt, weight: "bold", tracking: 1pt, s)
#let sun(size) = box(width: size,height: size,baseline: 12%)[#circle(radius:size/2,fill:gold)]
#set document(title: "PluPlu",author: "Alexy Khrabrov",description:"A fast C++ port of Lean")
#set page(width: 528pt, height: 792pt,margin:(x:54pt,top:61pt,bottom:58pt),
 header: context if counter(page).get().first() > 2 [
   #set text(fill: sea)
   #sun(9pt) #h(3pt) #label("PLUPLU") #h(1fr) #label("A FAST C++ PORT OF LEAN")
   #v(-5pt)
   #rule()
 ],
 footer: context if counter(page).get().first() > 2 [
   #rule()
   #v(-4pt)
   #set text(font:sans, size:9pt,fill:sea)
   #link("https://firstpair.org/books/pluplu/")[First Pair Press]
   #h(1fr)
   #counter(page).display("1")
 ])
#set text(font: ("STIX Two Text","STIX Two Math"), size:12.9pt, fill:ink, lang:"en")
#set par(leading: .59em,spacing:.92em)
#show heading: set text(font:sans,fill:sea,weight:"bold")
#show heading.where(level:1): set text(size:24pt)
#show heading.where(level:2): set text(size:15pt,fill:copper)
#let chapter = counter("chapter")
#show heading.where(level:1): it => {
  pagebreak(weak:true)
  if it.outlined {
    chapter.step()
    block(sticky:true,below:2pt)[#text(fill:copper)[#context label("CHAPTER  " + chapter.display("1"))]]
  }
  it
}
#show link: set text(fill:copper)
#show raw: set text(font:mono,size:9.5pt,fill:sea)
#show raw.where(block:true): it => block(
  width:100%,inset:(x:10pt,y:9pt),fill:sand,stroke:(left:2pt+gold),breakable:false
)[
 #set par(leading:.4em)
 #show raw: set text(font:mono,size:9.1pt)
 #it
]
#set table(inset:(x:7pt,y:6pt),stroke:none,fill:(x,y)=>if y==0 {sea} else if calc.odd(y) {sand} else {white})
#show table: set text(font:sans,size:10.3pt)
#show table.cell.where(y:0): set text(fill:white,weight:"bold")
#show table: it => block(breakable:false, it)
#show figure.caption: set text(font:sans,size:9.5pt,fill:sea)
#show figure: set block(breakable:false)
#counter(page).update(2)
#align(left)[
 #v(38pt)
 #block(width:100%, fill:sea, inset:(x:25pt,y:36pt))[
   #set text(font:sans,fill:white)
   #sun(14pt) #h(5pt) #text(fill:gold)[#label("THE LEAN KERNEL ARENA")]
   #v(14pt)
   #text(size:48pt,weight:"bold")[$title$]
   #v(2pt)
   #text(size:20pt,weight:"medium")[$subtitle$]
 ]
 #v(13pt)
 #link("https://chiefscientist.org/")[#text(font:sans,size:19pt)[$for(author)$$author$$endfor$]]
 #v(1fr)
 #line(length:28pt,stroke:2pt+gold)
 #v(5pt)
 #text(font:sans,size:12pt,weight:"medium",fill:sea)[First edition  ·  December 2026]
 #v(18pt)
 #rule()
 #v(6pt)
 #text(font:sans,weight:"bold",fill:sea)[$firstpair-publisher$] \
 #link("$firstpair-publisher-url$".replace("\\/", "/"))[firstpair.press]
 #v(9pt)
 Version $firstpair-version$ \
 Source commit #text(font:"Menlo",size:9pt)[$firstpair-commit$]
 #v(24pt)
]
#pagebreak()
#{
 set text(size:11.2pt)
 set par(leading:.38em,spacing:.48em)
 show outline.entry.where(level:1): set text(font:sans,weight:"bold",fill:sea)
 outline(depth:2,indent:1.4em)
}
$body$
