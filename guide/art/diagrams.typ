#let navy = rgb("#082c40")
#let gold = rgb("#f5be55")
#let red = rgb("#a33620")
#let sea = rgb("#126258")
#let sand = rgb("#f6f1e9")
#set document(title: "PluPlu • Three experiments")
#set page(width: 432pt, height: auto, margin: 15pt, fill: sand)
#set text(font: "Avenir Next", size: 11pt, fill: navy)
#set par(leading: 6pt)
#let top(a,b) = {
  set text(weight: "bold", tracking: .7pt, size: 8.5pt)
  a
  h(1fr)
  text(fill: red,b)
  v(4pt)
}
#let card(name, value, color, body) = block(fill: color, inset: (x: 5pt,y: 9pt), width: 100%, radius: 2pt)[
  #set text(fill: white)
  #align(center)[
    #text(size: 10pt,fill: gold, weight: "bold")[#value]
    #v(3pt)
    #text(font: "Menlo",size: 14pt,weight: "bold")[#name]
    #v(4pt)
    #text(size: 10pt)[#body]
  ]
]
#top("THE FOUR BINDERS","COUNT FROM THE RIGHT  ←")
#grid(columns: (1fr,1fr,1fr,1fr), gutter: 4pt,
  card("P", "3", navy,"Train claim"),
  card("Q", "2", navy,"Concert claim"),
  card("_hp", "1", red, "Train ticket"),
  card("hq", "0", sea, "Concert ticket"),
)
#pagebreak()
#top("THE EXPRESSION STORE", "6 WORDS  ×  4 BYTES")
#let slot(body) = block(width:100%,height:35pt,fill:navy, radius:1.5pt)[
  #align(center+horizon)[#text(fill:white,font:"Menlo",size:13pt,weight:"bold")[#body]]
]
#grid(columns:(1fr,)*6,gutter:2pt,..("w","a","b","c","hi","rep").map(slot))
#v(3pt)
#grid(columns:(1fr,)*6,gutter:2pt,..(168,172,176,180,184,188).map(n => align(left)[#text(size:10pt,weight:"bold")[#n]]))
#v(4pt)
#line(length: 100%, stroke: red + 1pt)
#v(0pt)
#text(size:10pt,weight:"medium")[Row 7 begins at byte 168 #h(1fr) Row 8 begins at byte 192]
#pagebreak()
#top("MATHLIB   /   DECEMBER 27", "EARLY AND LATE RUNS")
#let pair(title,a,b,al,bl) = {
  let bar(n,col) = block(fill:col,height:9pt,width:n*100%,radius:1pt)
  grid(columns:(118pt,57pt,1fr,56pt),column-gutter:6pt,row-gutter:2pt,align:(left+horizon,left+horizon,left+horizon,right+horizon),
    grid.cell(rowspan:2)[#text(weight:"bold")[#title]],
    text(font:"Menlo",size:9pt)[e61f5d0],bar(a,navy),text(weight:"medium")[#al],
    text(font:"Menlo",size:9pt)[79758f9],bar(b,red),text(weight:"medium")[#bl])
}
#pair("Elapsed seconds",7.46/9,8.296/9,"7.46","8.30")
#v(6pt)
#pair("CPU seconds",51.66/55,45.05/55,"51.66","45.05")
#v(6pt)
#pair("Billion instructions",271.7/280,197.3/280,"271.7","197.3")
#v(6pt)
#text(size: 9.8pt)[Each pair starts at zero and uses its own scale.]
